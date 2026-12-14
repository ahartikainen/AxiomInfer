#!/usr/bin/env python3
"""Deterministic, portable reference conformance cases (not proof certificates).

Expected numbers are calculated independently using Python integer/Fraction
arithmetic. JSON encodes rationals as numerator/denominator strings; generated
Lean guards call the actual reference APIs. Future Rust conformance tests can
consume the same JSON without translating the Lean implementation.
"""
from __future__ import annotations

import argparse
from fractions import Fraction as F
from itertools import product, permutations
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
DIRECTORY = Path('tests/pre_rust')
FIXTURES = Path('verification/pre-rust/fixtures.json')
IMPORTS = {
    'Numerics': ('AxiomInfer.Numerics.LocalBinaryRound', 'AxiomInfer.Numerics.Word64',
                 'AxiomInferL4Campaign.Elementary', 'AxiomInferConvergenceProvider.Log', 'Mathlib.Tactic.NormNum'),
    'Random': ('AxiomInfer.Execution.BoundedRandom', 'AxiomInferL4Campaign.RawTape', 'AxiomInfer.Probability.RealCategorical'),
    'Probability': ('AxiomInfer.MCMC.IntegerMetropolis', 'AxiomInfer.MCMC.RealMetropolis', 'Mathlib.Tactic.NormNum'),
    'HMC': ('AxiomInferL4Campaign.HMC',),
    'NUTS': ('AxiomInfer.MCMC.NUTS.NumericalTree', 'AxiomInfer.MCMC.NUTS.TreeBuilder', 'Mathlib.Tactic.NormNum'),
    'RMHMC': ('AxiomInfer.MCMC.RMHMC.NumericalSoftAbs', 'AxiomInferL4Campaign.Residual'),
    'Optimization': ('AxiomInfer.Optimization.NewtonCG',),
    'VI': ('AxiomInfer.Variational.StochasticRun',),
    'SMC': ('AxiomInfer.SMC.AnnealingDecision', 'AxiomInfer.SMC.Extinction',
            'AxiomInfer.SMC.NumericalResampling', 'Mathlib.Tactic.NormNum'),
    'Execution': ('AxiomInfer.Execution.CertifiedBatch',),
    'AD': ('AxiomInfer.Execution.CertifiedBatch',),
    'ContinuousMH': ('AxiomInfer.MCMC.ContinuousMetropolis', 'Mathlib.Tactic.NormNum'),
    'RationalMH': ('AxiomInfer.MCMC.RationalMetropolis', 'Mathlib.Tactic.FinCases', 'Mathlib.Tactic.NormNum'),
    'Reduction': ('AxiomInfer.Execution.FiniteBatch', 'Mathlib.Tactic.NormNum'),
    'Reroot': ('AxiomInfer.MCMC.NUTS.Reroot', 'AxiomInfer.MCMC.NUTS.CertifiedStopping'),
    'Coupled': ('AxiomInfer.MCMC.RMHMC.CoupledPolynomial', 'AxiomInfer.MCMC.RMHMC.VectorResidual', 'Mathlib.Tactic.NormNum'),
    'LBFGS': ('AxiomInfer.Optimization.DiagonalConvergence', 'AxiomInfer.Optimization.NewtonCG', 'Mathlib.Tactic.NormNum'),
    'HMCRun': ('AxiomInfer.MCMC.HMC.RepeatedTransition', 'Mathlib.Tactic.NormNum'),
    'VIRun': ('AxiomInferVIReference.PackedStochastic', 'Mathlib.Tactic.NormNum'),
    'SMCRun': ('AxiomInfer.SMC.RealParticleRun', 'AxiomInfer.SMC.ParticleStep', 'Mathlib.Tactic.NormNum'),
    'RawTape': ('AxiomInferL4Campaign.RawSource', 'Mathlib.Tactic.NormNum'),
    'Adaptive': ('AxiomInfer.SMC.AnnealingTape', 'Mathlib.Tactic.NormNum'),
    'Stationarity': ('AxiomInfer.Optimization.StationarityRun', 'Mathlib.Tactic.NormNum'),
    'Spectral': ('AxiomInfer.MCMC.RMHMC.CertifiedDenseMetric', 'AxiomInfer.MCMC.RMHMC.MatrixCertificate', 'Mathlib.Tactic.NormNum'),
}


def q(x):
    x = F(x)
    return f'({x.numerator} : ℚ)' if x.denominator == 1 else f'(({x.numerator} : ℚ) / {x.denominator})'


def integer(x):
    return f'({x} : Int)'


def ls(xs, render=str):
    return '[' + ','.join(render(x) for x in xs) + ']'


def opt(x, render=str):
    return 'none' if x is None else '(some ' + render(x) + ')'


def boolean(x):
    return 'true' if x else 'false'


def vec(xs, render=q):
    return f'(fun i : Fin {len(xs)} => {ls(xs, render)}[i.val]!)'


def point(x):
    return f'(RatInterval.point {q(x)})'


def interval(a, b):
    return f'⟨{q(a)},{q(b)},by norm_num⟩'


def enc(obj):
    if isinstance(obj, F):
        return f'{obj.numerator}/{obj.denominator}'
    if isinstance(obj, (tuple, list)):
        return [enc(x) for x in obj]
    if isinstance(obj, dict):
        return {k: enc(v) for k, v in obj.items()}
    return obj


def cases():
    groups = {g: [] for g in IMPORTS}

    def add(group, api, inputs, expected, expr, relation='equal'):
        rows = groups[group]
        rows.append(({'id': f'{group.lower()}-{len(rows)+1:03d}', 'api': api,
                      'input': enc(inputs), 'relation': relation,
                      'expected': enc(expected)}, expr))

    # Numerical fixtures: integer rounding, signed overflow, exact endpoint
    # extrema, and elementary-function domain/budget checks.
    for p, x in product((0, 3, 10), (F(-7, 3), F(-1, 2), F(-1, 3), F(0), F(1, 3), F(3, 2), F(7, 3))):
        lo, hi = x * 2**p // 1, -((-x * 2**p) // 1)
        add('Numerics', 'roundDown/roundUp', {'bits': p, 'x': x}, [lo, hi],
            f'(roundDown {p} {q(x)}, roundUp {p} {q(x)}) == ({integer(lo)},{integer(hi)})')
    for x in (F(i, 2) for i in range(-9, 10, 2)):
        add('Numerics', 'nearestEven', {'x': x}, round(x),
            f'nearestEven {q(x)} == {integer(round(x))}')
    mi, ma = -2**63, 2**63-1
    for a,b in [(mi,1),(ma,-1),(mi,mi),(ma,ma),(0,mi),(-1,mi),(mi,-1),(ma,1),(0,ma),(-2,ma)]:
        r = a-b
        result = r if mi <= r <= ma else None
        add('Numerics', 'checkedSub64', {'a': str(a), 'b': str(b)}, None if result is None else str(result),
            f'(checkedSub64 (Int64.ofInt {integer(a)}) (Int64.ofInt {integer(b)})).map Int64.toInt == {opt(result, integer)}')
    for a,b,c,d in [(-3,-1,-4,-2),(-2,3,-4,5),(0,0,-1,2),(-3,0,1,7),(1,4,0,5),(1,4,-7,-1)]:
        products = [a*c,a*d,b*c,b*d]
        lo,hi = min(products),max(products)
        add('Numerics', 'RatInterval.mul', {'left': [a,b], 'right':[c,d]}, [lo,hi],
            f'ends (({interval(a,b)} : RatInterval).mul {interval(c,d)}) == ({q(lo)},{q(hi)})')
    for p,x in product((0,4,12), (F(0), F(1,4), F(2), F(4), F(9))):
        add('Numerics','sqrtBracket',{'x':x,'bits':p},x,
            f'(sqrtBracket {q(x)} {p}).any (fun b => 0 <= b.lo && b.lo*b.lo <= {q(x)} && {q(x)} <= b.hi*b.hi)',
            'nonnegative_squared_endpoints_enclose_input')
    add('Numerics','sqrtBracket',{'x':-1,'bits':12},None,'(sqrtBracket (-1) 12).isNone')
    for u,a,b in product(((-3,-3),(-1,-1),(-2,0),(0,0)), ((0,0),(0,1)), ((1,1),(3,3))):
        lo,hi=min(0,a[0]-b[1]),min(0,a[1]-b[0])
        status='accept' if u[1]<=lo else 'reject' if hi<u[0] else 'ambiguous'
        e=lambda z:f'⟨{integer(z[0])},{integer(z[1])},by decide⟩'
        add('Numerics','gridMH',{'log_uniform':u,'old_energy':a,'new_energy':b},status,
            f'gridMH {e(u)} {e(a)} {e(b)} == .{status}')
    # Independent high-precision decimal references are used only for regression
    # (not as mathematical certificates). Require overlap within a tight width.
    from decimal import Decimal, localcontext
    with localcontext() as ctx:
        ctx.prec = 70
        for x in (F(1,2),F(1),F(2),F(3)):
            y = (Decimal(x.numerator)/Decimal(x.denominator)).ln()
            center=F(y).limit_denominator(10**12)
            tol=F(1,10**9)
            add('Numerics','logSeriesInterval',{'x':x,'terms':32},[center-tol,center+tol],
                f'(logSeriesInterval {point(x)} 32).any (fun b => b.lo <= {q(center+tol)} && {q(center-tol)} <= b.hi && b.width <= {q(2*tol)})','overlap_and_width')
        for x in (F(-2),F(-1,2),F(0),F(1,2),F(2)):
            y = (Decimal(x.numerator)/Decimal(x.denominator)).exp()
            center=F(y).limit_denominator(10**12); tol=F(1,10**9)
            add('Numerics','expEnclose',{'x':x,'terms':18,'parts':4},[center-tol,center+tol],
                f'(expEnclose {q(x)} 18 4).any (fun b => b.lo <= {q(center+tol)} && {q(center-tol)} <= b.hi && b.width <= {q(2*tol)})','overlap_and_width')
    add('Numerics','logSeriesInterval',{'x':0,'terms':32},None,'(logSeriesInterval (RatInterval.point 0) 32).isNone')
    add('Numerics','expEnclose',{'x':3,'terms':18,'parts':2},None,'(expEnclose 3 18 2).isNone')
    # The exact finite uniform rank contract is independent of the PRNG.
    for cap,bound in ((0,1),(7,0),(7,3),(8,4),(9,4),(11,12),(17,5)):
        usable = 0 if bound == 0 else (cap//bound)*bound
        words = list(range(cap+2))
        expected = [w%bound if w < usable else None for w in words]
        add('Random','boundedRank',{'capacity':cap,'bound':bound,'words':words},expected,
            f'({ls(words)}.map (boundedRank {cap} {bound})) == {ls(expected,opt)}')
    for w in ([],[0],[1],[0,2,0,3],[2,1,2],[0,0,5],[5,0,0]):
        expected = [i for i,n in enumerate(w) for _ in range(n)]+[None,None]
        add('Random','selectRank',{'weights':w,'ranks':list(range(sum(w)+2))},expected,
            f'((List.range {sum(w)+2}).map (selectRank {ls(w)})) == {ls(expected,opt)}')
    for base,a,b in ((1,0,0),(2,0,1),(16,7,15),(16,7,16),(0,1,0),(2,2**63,0),(2,2**63-1,1)):
        val = a*base+b
        expected = val if base>0 and b<base and val<2**64 else None
        add('Random','packPair',{'base':str(base),'a':str(a),'b':str(b)}, None if expected is None else str(expected),
            f'(packPair {base} {a} {b}).map UInt64.toNat == {opt(expected)}')
    for bits,rank in ((0,0),(1,0),(1,1),(3,2),(4,15),(7,17)):
        add('Random','uniformCell',{'bits':bits,'rank':rank},[F(rank,2**bits),F(rank+1,2**bits)],
            f'ends (uniformCell {bits} {rank}) == ({q(F(rank,2**bits))},{q(F(rank+1,2**bits))})')
    # Log-domain rejection comparisons with exact threshold, tie and overlap.
    for neg,lu,lv in product((False,True),(F(-2),F(-1),F(0)),(F(-1),F(-1,2),F(0))):
        threshold=-(lu+1)**2/2
        accepted=lv<=threshold
        exp=lu if neg else -lu
        expected={'status':'accepted','value':exp} if accepted else {'status':'exhausted_trial'}
        e=f'(gaussianSeriesDecision {boolean(neg)} {point(lu)} {point(lv)}).map (fun r => r.map ends) == '
        e+=f'some (some ({q(exp)},{q(exp)}))' if accepted else 'some none'
        add('Random','gaussianSeriesDecision',{'negative':neg,'log_proposal':lu,'log_accept':lv},expected,e)
    add('Random','gaussianSeriesTrialBox',{'proposal':[0,1],'accept':F(1,2),'terms':16},None,
        f'(gaussianSeriesTrialBox 16 false {interval(0,1)} {point(F(1,2))}).isNone')
    for w in ([0,2,0,2],[1,1,1,1],[0,0,0,0]):
        total=sum(w)
        for u in (F(0),F(1,4),F(1,2),F(3,4),F(1)):
            r=total*u
            idx=next((i for i in range(len(w)) if sum(w[:i])<=r<sum(w[:i+1])),None)
            add('Random','boxRealSelect',{'weights':w,'uniform':u},idx,
                f'boxRealSelect 12 (fun i => RatInterval.point ({ls(w,q)}[i]!)) 4 {point(u)} == {opt(idx)}')
    # Verify actual finite MH transitions on an asymmetric proposal table.
    # Expected transition uses independently expanded categorical cells and
    # integer forward/reverse flux; no invocation of the implementation.
    for a,b in product(range(4),repeat=2):
        cap=max(1,a)
        expected=[r < min(a,b) if r < cap else None for r in range(cap+2)]
        add('Probability','integerAccept',{'forward_flux':a,'reverse_flux':b,'ranks':list(range(cap+2))},expected,
            f'((List.range {cap+2}).map (integerAccept {a} {b})) == {ls(expected,lambda v:opt(v,boolean))}')
    for a,b,u in product((0,1,4),(0,1,2),(F(0),F(1,4),F(1,2),F(3,4))):
        expected=a>0 and u*a<b
        add('Probability','checkedFlux',{'forward_flux':a,'reverse_flux':b,'uniform':u},expected,
            f'checkedFlux {point(a)} {point(b)} {point(u)} == some {boolean(expected)}')
    add('Probability','checkedFlux',{'forward_bounds':[1,1],'reverse_bounds':[0,1],'uniform':F(1,2)},None,
        f'(checkedFlux {point(1)} {interval(0,1)} {point(F(1,2))}).isNone')
    table=[[1,3],[2,2]]
    for weights,x in product(([0,1],[1,0],[1,1],[2,3]),range(2)):
        proposals = [j for j,n in enumerate(table[x]) for _ in range(n)]
        for pr,y in enumerate(proposals):
            a,b=weights[x]*table[x][y],weights[y]*table[y][x]
            ranks=list(range(max(1,a)+1))
            expected=[(y if r<min(a,b) else x) if r<max(1,a) else None for r in ranks]
            add('Probability','integerStep',{'weights':weights,'proposal_table':table,'state':x,'proposal_rank':pr,'accept_ranks':ranks},expected,
                f'(({ls(ranks)}.map (fun r => (integerStep {vec(weights,str)} asymmetric {x} {pr} (fun _ => r)).map Fin.val))) == {ls(expected,opt)}')
    # Independent exact scalar leapfrog on each coordinate of a 2D phase.
    for n,bits,initial,ks,vs in product((0,1,3),(6,12),(((F(1,3),F(-2)),(F(0),F(1,2))),),
                                         ((F(-1,6),F(-1,4)),(F(0),F(0))),((F(1,3),F(1,2)),)):
        startq,startp=initial
        outq,outp=list(startq),list(startp)
        for _ in range(n):
            for i in range(2):
                outp[i]+=ks[i]*outq[i]
                outq[i]+=vs[i]*outp[i]
                outp[i]+=ks[i]*outq[i]
        exp=(outq,outp)
        g,v=f'(boxScale {vec(ks)})',f'(boxScale {vec(vs)})'
        start=f'(boxPoint {vec(startq)},boxPoint {vec(startp)})'
        actual=f'boxIntegrate {bits} {g} {v} {n} {start}'
        add('HMC','boxIntegrate',{'bits':bits,'steps':n,'q':startq,'p':startp,'half_kick':ks,'drift':vs},exp,
            f'phaseEncloses ({actual}) {vec(outq)} {vec(outp)}','encloses')
        add('HMC','cachedBoxIntegrate',{'bits':bits,'steps':n,'q':startq,'p':startp,'half_kick':ks,'drift':vs},
            {'calls':n+1,'same_enclosure_as_uncached':True},
            f'(let c := cachedBoxIntegrate {bits} {g} {v} {n} (initBoxCache {g} {start}); c.calls == {n+1} && phaseEnds c.state == phaseEnds ({actual}))')
    # Tree order and progressive rank selection with empty/zero subtrees.
    for left,right in (([],[]),([],[2]),([2],[]),([0,2],[0,3]),([1,0],[2,1]),([0,0],[0])):
        expected=[i for i,n in enumerate(left+right) for _ in range(n)]+[None]
        add('NUTS','mergeRank',{'left':left,'right':right,'ranks':list(range(len(expected)))},expected,
            f'((List.range {len(expected)}).map (mergeRank {ls(left)} {ls(right)})) == {ls(expected,opt)}')
    for depth,initial in product(range(5),(0,11)):
        out=[initial+i for i in range(2**depth)]
        add('NUTS','buildTree.flatten',{'depth':depth,'initial':initial,'step':'increment'},out,
            f'(buildTree (fun n : Nat => n+1) {depth} {initial}).flatten == {ls(out)}')
    for a,b in product(((-3,-1),(-1,1),(0,0),(1,3)),repeat=2):
        status='stop' if a[1]<0 or b[1]<0 else 'continue' if a[0]>=0 and b[0]>=0 else 'refine'
        add('NUTS','stopDecision',{'left':a,'right':b},status,
            f'stopDecision {interval(*a)} {interval(*b)} == .{status}')
    # RMHMC scalar SoftAbs and fixed-point contraction: test exact zero,
    # parity, nonpositive alpha, and invalid contraction factors.
    for alpha in (F(1,4),F(1),F(2),F(8)):
        add('RMHMC','softAbsEnclose',{'alpha':alpha,'x':0,'terms':12,'parts':4},[1/alpha,1/alpha],
            f'(softAbsEnclose {q(alpha)} 0 12 4).map ends == some ({q(1/alpha)},{q(1/alpha)})')
        for x in (F(1,2),F(1)):
            add('RMHMC','softAbsEnclose',{'alpha':alpha,'x':x,'terms':24,'parts':32},'same_nonempty_positive_bounds_at_opposite_signs',
                f'(let a := softAbsEnclose {q(alpha)} {q(x)} 24 32; a.any (fun b => b.lo > 0) && a.map ends == (softAbsEnclose {q(alpha)} {q(-x)} 24 32).map ends)','metamorphic')
    for a in (0,-1):
        add('RMHMC','softAbsEnclose',{'alpha':a,'x':1},None,f'(softAbsEnclose {q(a)} 1 12 4).isNone')
    for x,c,y in ((0,F(0),1),(2,F(1,2),1),(-2,F(3,4),-1),(0,F(7,8),1)):
        # True fixed point of F(z)=c*z+(y-c*x), hence known independently.
        root=F(y-c*x)/(1-c)
        add('RMHMC','rootEnclosure',{'iterate':x,'contraction':c,'map_at_iterate':y},root,
            f'(rootEnclosure {q(x)} {q(c)} {point(y)}).any (fun b => encloses b {q(root)})','encloses')
    for c in (-1,1,2):
        add('RMHMC','rootEnclosure',{'iterate':0,'contraction':c,'map_at_iterate':0},None,
            f'(rootEnclosure 0 {q(c)} (RatInterval.point 0)).isNone')
    # Optimizer checks on analytical diagonal quadratics and Armijo boundary.
    for x,h in product((-3,-1,0,1,3),(1,2)):
        gradient=2*h*x
        # Ray chosen as -gradient, exact objective evaluated independently.
        for t in (F(1,8),F(1,2)):
            old=h*x*x; new=h*(x-t*gradient)**2; slope=-gradient**2
            # Contract requires strictly negative slope and sufficient decrease.
            expected=slope<0 and new <= old+t*slope/2
            add('Optimization','certifiedArmijo',{'old':old,'new':new,'slope':slope,'c':F(1,2),'step':t},expected,
                f'certifiedArmijo {point(old)} {point(new)} {point(slope)} (1/2) {q(t)} == {boolean(expected)}')
    for x in (-4,-1,0,1,4):
        # Exactly solvable f(x)=x^2, first admissible Armijo step is 1/2.
        expr=(f'(match lbfgsStep 12 3 1 0 (1/2) [1,1/2,1/4] squareEval squareGrad (optState {q(x)}) with\n'
              + ('  | .stationary => true\n' if x==0 else '  | .progress s => s.position 0 == 0 && s.history.length == 1\n')+'  | _ => false)')
        add('Optimization','lbfgsStep',{'x':x,'objective':'square','steps':[1,'1/2','1/4']},
            {'status':'stationary' if x==0 else 'progress','position':0},expr,'status_and_position')
    for g,h,r in ((-2,2,2),(-2,2,F(1,2)),(-2,-1,1),(0,2,1),(1,0,1)):
        add('Optimization','cgRun',{'gradient':g,'hessian':h,'radius':r,'iterations':4},'feasible_nonincreasing_model',
            f'(let g : QPoint 1 := fun _ => {q(g)}; let H : QPoint 1 → QPoint 1 := fun v i => {q(h)}*v i; let z := (cgRun {q(r)} 0 12 g H 4 (cgInit g)).state; squaredNormQ z.step <= {q(r*r)} && quadraticModel g H z.step <= 0)','invariant')
    # Gaussian variational location/scale gradient at unit scale, deterministic
    # antithetic noise. The analytic expectation is not a call to Lean.
    for mu,noise in product((-2,0,2),((-1,1),(0,0),(-2,0,2))):
        # Target log density -theta^2/2; E_sample(g), E_sample(g*noise+1).
        gl=sum(-(mu+e) for e in noise)/F(len(noise))
        gs=sum(-(mu+e)*e+1 for e in noise)/F(len(noise))
        eta=F(1,4); out=(F(mu)+eta*gl,eta*gs)
        add('VI','meanFieldStep',{'location':mu,'log_scale':0,'noise':noise,'step':eta,'target':'standard-normal'},out,
            f'(meanFieldStep 12 8 1 {q(eta)} (1/512) (mfState {q(mu)}) (fun j : Fin {len(noise)} => fun _ => RatInterval.point ({ls(noise,q)}[j.val]!)) normalGrad).any (fun s => |s.location 0 - {q(out[0])}| <= 1/512 && |s.logScale 0 - {q(out[1])}| <= 1/512)','absolute_error_le_1/512')
    add('VI','meanFieldStep',{'batch_size':0},None,'(meanFieldStep 12 8 1 (1/4) 0 (mfState 0) (fun _ : Fin 0 => fun _ => RatInterval.point 0) normalGrad).isNone')
    for xs in ([],[1,2,3],[1,0,3],[0],[2,3,0]):
        expected=None if 0 in xs else sum(xs)
        add('VI','stochasticRun',{'tape':xs,'step':'add unless zero'},expected,
            f'stochasticRun (fun (s r : Nat) => if r == 0 then none else some (s+r)) {ls(xs)} 0 == {opt(expected)}')
    # A two-coordinate full-rank update. Check the strict lower entry and
    # the untouched upper/diagonal entries, not just location.
    for lower,noise in product((F(0),F(1,2)),((1,-1),(-1,1),(2,0))):
        mu=[F(1),F(-1)]; z=list(map(F,noise)); theta=[mu[0]+z[0],mu[1]+lower*z[0]+z[1]]
        g=[-v for v in theta]; eta=F(1,4)
        loc=[mu[i]+eta*g[i] for i in range(2)]
        diag=[eta*(g[i]*z[i]+1) for i in range(2)]
        expected_lower=lower+eta*g[1]*z[0]
        e=(f'(fullRankStep 12 8 1 (1/4) (1/512) (frState {q(lower)}) (fun _ : Fin 1 => (fun i : Fin 2 => RatInterval.point ({ls(noise,q)}[i.val]!))) normalGrad2).any '
           f'(fun s => |s.location 0 - {q(loc[0])}| <= 1/512 && |s.location 1 - {q(loc[1])}| <= 1/512 && '
           f'|s.logDiagonal 0 - {q(diag[0])}| <= 1/512 && |s.logDiagonal 1 - {q(diag[1])}| <= 1/512 && '
           f'|s.strictLower 1 0 - {q(expected_lower)}| <= 1/512 && s.strictLower 0 1 == 0 && s.strictLower 0 0 == 0 && s.strictLower 1 1 == 0)')
        add('VI','fullRankStep',{'location':mu,'log_diagonal':[0,0],'lower_10':lower,'noise':noise,'step':eta},
            {'location':loc,'log_diagonal':diag,'lower_10':expected_lower,'other_lower_entries':0},e,'absolute_error_le_1/512')
    # Population weights: exact rank counts, extinction, ESS threshold and
    # the first allowed temperature step. Uncertainty is not a false branch.
    for ws in ([0,0,0],[1,1,1],[0,2,1],[1,3,8],[4,0,0]):
        t=sum(ws); caps=17; words=list(range(caps+1)); expanded=[i for i,w in enumerate(ws) for _ in range(w)]
        exp=[expanded[w%t] if t and w<(caps//t)*t else None for w in words]
        add('SMC','resampleBatch',{'capacity':caps,'weights':ws,'words':words},exp,
            f'resampleBatch {caps} {ls(ws)} {ls(words)} == {ls(exp,opt)}')
        if t:
            for threshold in (F(1),F(2),F(3),F(5,2)):
                expected=t*t < threshold*sum(w*w for w in ws)
                add('SMC','essBoxChoice',{'weights':ws,'threshold':threshold},expected,
                    f'essBoxChoice 12 3 {q(threshold)} (fun i => RatInterval.point ({ls(ws,q)}[i.val]!)) == some {boolean(expected)}')
            for i,w in enumerate(ws):
                add('SMC','normalizedBox',{'weights':ws,'index':i},F(w,t),
                    f'(normalizedBox 12 (fun i : Fin 3 => RatInterval.point ({ls(ws,q)}[i.val]!)) {i}).any (fun b => encloses b {q(F(w,t))})','encloses')
        else:
            add('SMC','normalizedBox',{'weights':ws,'index':0},None,
                '(normalizedBox 12 (fun _ : Fin 3 => RatInterval.point 0) 0).isNone')
    for a,b,status in ((0,0,'extinct'),(0,1,'unresolved'),(1,2,'positive'),(-1,1,'unresolved')):
        add('SMC','weightStatus',{'total_bounds':[a,b]},status,f'weightStatus {interval(a,b)} == .{status}')
    for weights in ([1,1,1],[1,2,4],[1,1,8]):
        for threshold in (F(2),F(3),F(4)):
            jumps=[4,3,2,1]
            def allowed(k):
                ws=[w**k for w in weights]
                return sum(ws)**2>=threshold*sum(w*w for w in ws)
            exp=next((k for k in jumps if allowed(k)),None)
            add('SMC','annealChoose',{'weights':weights,'threshold':threshold,'jumps':jumps},{'resolved':True,'jump':exp},
                f'annealChoose 12 3 {q(threshold)} (fun i => RatInterval.point ({ls(weights,q)}[i.val]!)) {ls(jumps)} == some {opt(exp)}')
    # All order/mask combinations at a three-lane synchronization point;
    # each inactive failing lane is skipped, each active failure is atomic.
    for order,mask in product(permutations(range(3)),((True,True,True),(False,True,True),(True,False,True),(False,False,False))):
        inv=tuple(order.index(i) for i in range(3)); xs=[3,7,11]; draws=[5,13,17]
        expected=[xs[i]+draws[i] if mask[i] else xs[i] for i in range(3)]
        add('Execution','validatedBatch',{'order':order,'inverse':inv,'active':mask,'state':xs,'draws':draws},expected,
            f'(validatedBatch {vec(order,lambda i:f"({i} : Fin 3)")} {vec(inv,lambda i:f"({i} : Fin 3)")} {vec(mask,boolean)} (fun _ (s r : Nat) => some (s+r)) {vec(xs,str)} {vec(draws,str)}).map List.ofFn == some {ls(expected)}')
    for mask in ((True,False,True),(False,True,False),(False,False,False)):
        exp=None if mask[1] else [8 if mask[0] else 3,7,28 if mask[2] else 11]
        add('Execution','validatedBatch',{'active':mask,'failed_lane':1,'state':[3,7,11],'draws':[5,13,17]},exp,
            f'(validatedBatch (fun i : Fin 3 => i) (fun i => i) {vec(mask,boolean)} (fun i (s r : Nat) => if i == 1 then none else some (s+r)) {vec([3,7,11],str)} {vec([5,13,17],str)}).map List.ofFn == {opt(exp,ls)}')
    add('Execution','validatedBatch',{'order':[0,0,0],'inverse':[0,1,2]},None,
        '(validatedBatch (fun _ : Fin 3 => 0) (fun i => i) (fun _ => true) (fun _ (s r : Nat) => some (s+r)) (fun _ => 0) (fun _ => 1)).isNone')
    # Cache-key changes are independently enumerated, including the actual
    # input array. No cache-hit test claims AxiomAD oracle correctness.
    add('AD','lookupTape',{'key':'baseline','input':['1/3','-2/1']},42,'lookupTape tape key tape.input == some 42')
    for field,value in (('run','2'),('chain','2'),('evaluation','2'),('modelRevision','2'),('inputRevision','2'),('generation','2'),('backend','.cpuParallel'),('device','2'),('precision','.binary32'),('order','.hessian')):
        add('AD','lookupTape',{'changed_key_field':field,'new_value':value},None,
            f'(lookupTape tape {{key with {field} := {value}}} tape.input).isNone')
    for xs in ([F(1,3)], [F(1,3),F(2)], [F(-2),F(1,3)], []):
        add('AD','lookupTape',{'key':'baseline','input':xs},None,
            f'(lookupTape tape key #{ls(xs,q)}).isNone')
    add('AD','cacheRead',{'cache':'invalidated','key':'baseline'},None,'(cacheRead (invalidateTape tape) key tape.input).isNone')
    from .pre_rust_extended import append_cases
    append_cases(add)
    from .pre_rust_extended import append_completion_cases
    append_completion_cases(add)
    return groups


OPEN = {
    'Numerics':'AxiomInfer.Numerics AxiomInfer.Campaign AxiomInfer.Provider',
    'Random':'AxiomInfer.Numerics AxiomInfer.Probability AxiomInfer.Execution AxiomInfer.Campaign AxiomInfer.Provider',
    'Probability':'AxiomInfer.Finite AxiomInfer.Numerics',
    'HMC':'AxiomInfer.Numerics AxiomInfer.HMC',
    'NUTS':'AxiomInfer.Numerics AxiomInfer.NUTS',
    'RMHMC':'AxiomInfer.Numerics AxiomInfer.RMHMC',
    'Optimization':'AxiomInfer.Numerics AxiomInfer.Optimization',
    'VI':'AxiomInfer.Numerics AxiomInfer.Variational',
    'SMC':'AxiomInfer.Numerics AxiomInfer.SMC',
    'Execution':'AxiomInfer.Execution',
    'AD':'AxiomInfer.Execution',
    'ContinuousMH':'AxiomInfer.Numerics AxiomInfer.Continuous',
    'RationalMH':'AxiomInfer.Finite',
    'Reduction':'AxiomInfer.Numerics AxiomInfer.Execution',
    'Reroot':'AxiomInfer.NUTS',
    'Coupled':'AxiomInfer.Numerics AxiomInfer.RMHMC',
    'LBFGS':'AxiomInfer.Numerics AxiomInfer.Optimization',
    'HMCRun':'AxiomInfer.Numerics AxiomInfer.HMC',
    'VIRun':'AxiomInfer.Numerics AxiomInfer.Variational',
    'SMCRun':'AxiomInfer.Numerics AxiomInfer.SMC AxiomInfer.Finite',
    'RawTape':'AxiomInfer.Numerics AxiomInfer.Campaign AxiomInfer.Provider AxiomInfer.Probability',
    'Adaptive':'AxiomInfer.Numerics AxiomInfer.SMC',
    'Stationarity':'AxiomInfer.Numerics AxiomInfer.Optimization',
    'Spectral':'AxiomInfer.Numerics AxiomInfer.RMHMC AxiomInfer.HMC',
}
HELPERS = {
    'Probability': '''def asymmetric : IntegerProposal 2 where
  mass := fun x y => if x = 0 then (if y = 0 then 1 else 3) else 2
  total := 4
  positive := by decide
  row_sum := by decide
''',
    'HMC': '''def phaseEnds (z : Phase (BoxVec 2)) := (List.ofFn (fun i => ends (z.1 i)), List.ofFn (fun i => ends (z.2 i)))
def phaseEncloses (z : Phase (BoxVec 2)) (q p : Fin 2 → ℚ) : Bool :=
  (List.ofFn (fun i : Fin 2 => encloses (z.1 i) (q i) && encloses (z.2 i) (p i))).all id
''',
    'Optimization': '''def squareEval (x : QPoint 1) : RatInterval := RatInterval.point (x 0*x 0)
def squareGrad (x : QPoint 1) : Fin 1 → RatInterval := fun i => RatInterval.point (2*x i)
def optState (x : ℚ) : LBFGSState 1 := ⟨fun _ => x,[]⟩
''',
    'VI': '''def mfState (mu : ℚ) : MeanFieldState 1 := ⟨fun _ => mu,fun _ => 0⟩
def normalGrad (x : Box 1) : Box 1 := fun i => (RatInterval.point 0).sub (x i)
def normalGrad2 (x : Box 2) : Box 2 := fun i => (RatInterval.point 0).sub (x i)
def frState (low : ℚ) : FullRankState 2 := ⟨fun i => if i = 0 then 1 else -1,fun _ => 0,fun i j => if i = 1 && j = 0 then low else 0⟩
''',
    'AD': '''def key : TapeKey := ⟨1,1,1,1,1,1,.cpuSerial,1,.binary64,.gradient⟩
def tape : NumericalTape Nat := ⟨key,#[1/3,-2],42⟩
''',
}


def artifacts():
    from .pre_rust_extended import HELPERS as EXTENDED_HELPERS
    groups = cases()
    result = {}
    result[FIXTURES] = json.dumps({'schema_version':1,'rational_encoding':'exact numerator/denominator string',
        'policy':'Independent deterministic reference cases; not proofs or native certificates.',
        'groups':{g:[r for r,_ in rows] for g,rows in groups.items()}},indent=2,sort_keys=True)+'\n'
    for group,rows in groups.items():
        code = '\n'.join('import '+m for m in IMPORTS[group])+'\n\n'
        code += '-- Generated by tools/pre_rust_fixtures.py; edit the generator, not this file.\n'
        code += f'namespace AxiomInfer.PreRust{group}\nopen {OPEN[group]}\n\n'
        if group in ('Numerics','Random','HMC','RMHMC'):
            code += 'def ends (b : RatInterval) : ℚ × ℚ := (b.lo,b.hi)\n'
        if group in ('HMC','RMHMC','SMC'):
            code += 'def encloses (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)\n'
        code += HELPERS.get(group,EXTENDED_HELPERS.get(group,''))+'\n'
        for row,expr in rows:
            code += f'-- {row["id"]}: {row["api"]}\n#guard {expr}\n'
        code += f'\nend AxiomInfer.PreRust{group}\n'
        result[DIRECTORY/(group+'.lean')] = code
    return result


def check(root=ROOT):
    for path,text in artifacts().items():
        if not (root/path).is_file() or (root/path).read_text(encoding='utf-8') != text:
            raise ValueError(f'generated conformance fixture differs: {path}')


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('command', choices=['generate','check'])
    args=parser.parse_args()
    if args.command=='generate':
        for path,text in artifacts().items():
            (ROOT/path).parent.mkdir(parents=True,exist_ok=True)
            (ROOT/path).write_text(text,encoding='utf-8')
    check()
    print({k:len(v) for k,v in cases().items()})


if __name__=='__main__':
    main()
