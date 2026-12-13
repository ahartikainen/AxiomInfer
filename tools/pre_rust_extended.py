"""Additional independent oracles and multi-step reference regressions.

These cases are deliberately scoped to existing executable APIs. They do not
supply a missing sampler, model compiler, checkpoint protocol, or convergence
proof. Keep the original 455 fixture IDs unchanged.
"""
from fractions import Fraction as F
from itertools import product, permutations
from math import prod

from .pre_rust_fixtures import q, vec, ls, point, interval, opt, boolean


HELPERS = {
    'RationalMH': '''def proposal : RationalProposal 2 where
  mass := fun x y => if x = 0 then 1/2 else if y = 0 then 1/3 else 2/3
  nonneg := by
    intro x y
    fin_cases x <;> fin_cases y <;> norm_num
  row_sum := by
    intro x
    fin_cases x <;> norm_num [Fin.sum_univ_two]
''',
    'Reduction': '''def containsQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
''',
    'Coupled': '''def ends (b : RatInterval) : ℚ × ℚ := (b.lo,b.hi)
def containsQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
-- V(x,y) = x^4/4 + y^4/4 + x^2*y + 2*x*y + y^2/2.
def potential : MultiPoly 2 :=
  let x : MultiPoly 2 := .var 0
  let y : MultiPoly 2 := .var 1
  .add (.add (.mul (.constant (1/4)) (.mul (.mul x x) (.mul x x)))
             (.mul (.constant (1/4)) (.mul (.mul y y) (.mul y y))))
       (.add (.add (.mul (.mul x x) y) (.mul (.constant 2) (.mul x y)))
             (.mul (.constant (1/2)) (.mul y y)))
''',
    'LBFGS': '''def containsQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
def diagEval (x : QPoint 2) : RatInterval := RatInterval.point (x 0*x 0 + 2*x 1*x 1)
def diagGrad (x : QPoint 2) : IVec 2 := fun i => RatInterval.point ((if i = 0 then 2 else 4)*x i)
def rosenEval (x : QPoint 2) : RatInterval := RatInterval.point ((1-x 0)^2+100*(x 1-x 0*x 0)^2)
def rosenGrad (x : QPoint 2) : IVec 2 := fun i => RatInterval.point (if i = 0 then
  2*(x 0-1)-400*x 0*(x 1-x 0*x 0) else 200*(x 1-x 0*x 0))
''',
    'HMCRun': '''def config (eps : ℚ) : QuadraticConfig 1 := ⟨fun _ => 1,fun _ => 1,eps,by decide,by decide⟩
def draw (p u : ℚ) : BoxDraw 1 := ⟨fun _ => RatInterval.point p,RatInterval.point u⟩
def start (x : ℚ) : BoxVec 1 := fun _ => RatInterval.point x
def containsQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
''',
    'VIRun': '''def mf (x : ℚ) : MeanFieldState 1 := ⟨fun _ => x,fun _ => 0⟩
def fr (x y : ℚ) : FullRankState 2 := ⟨fun i => if i = 0 then x else y,fun _ => 0,fun _ _ => 0⟩
def grad {d : Nat} (b : Box d) : Box d := fun i => (RatInterval.point 0).sub (b i)
def noiseMF : Fin 2 → Box 1 := fun j _ => RatInterval.point (if j = 0 then -1 else 1)
def noiseFR : Fin 4 → Box 2 := fun j i => RatInterval.point (if (j.val / (2^i.val)) % 2 = 0 then -1 else 1)
-- Materialize finite outputs between steps. Otherwise repeated calls to the
-- reference's lazy coordinate functions recompute the entire previous batch.
def snapshot {d : Nat} (v : Fin d → ℚ) : Fin d → ℚ :=
  let xs := List.ofFn v
  fun i => xs[i.val]!
def snapshotMatrix {d : Nat} (v : Fin d → Fin d → ℚ) : Fin d → Fin d → ℚ :=
  let xs := List.ofFn (fun i => List.ofFn (v i))
  fun i j => (xs[i.val]!)[j.val]!
def mfUpdate (s : MeanFieldState 1) (eta : ℚ) :=
  (meanFieldStep 18 12 1 eta (1/65536) s noiseMF grad).map (fun t =>
    (⟨snapshot t.location,snapshot t.logScale⟩ : MeanFieldState 1))
def frUpdate (s : FullRankState 2) (eta : ℚ) :=
  (fullRankStep 18 12 1 eta (1/65536) s noiseFR grad).map (fun t =>
    (⟨snapshot t.location,snapshot t.logDiagonal,snapshotMatrix t.strictLower⟩ : FullRankState 2))
''',
    'SMCRun': '''def containsQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
def stageA : RealBoxStage 2 := ⟨fun i => RatInterval.point (if i = 0 then 1 else 3),
  fun i j => RatInterval.point (if i = 0 then 1/2 else if j = 0 then 0 else 1)⟩
def stageB : RealBoxStage 2 := ⟨fun i => RatInterval.point (if i = 0 then 2 else 1),
  fun i j => RatInterval.point (if i = j then 1 else 0)⟩
def extinctStage : RealBoxStage 2 := {stageB with potential := fun _ => RatInterval.point 0}
def initial : RealBoxPopulation 2 2 := ⟨fun i => i,RatInterval.point 1⟩
def anc : IntegerProposal 2 := ancestorProposal (fun i => if i = 0 then 1 else 2) (by decide)
def mutateQ : IntegerProposal 2 where
  mass := fun i j => if i = 0 then 1 else if j = 0 then 0 else 2
  total := 2
  positive := by decide
  row_sum := by decide
''',
}


def boxvec(xs):
    return f'(fun i : Fin {len(xs)} => RatInterval.point ({ls(xs,q)}[i.val]!))'


def finite_matrix(xs, render=q):
    # Nested function lists are unnecessary; use a finite list of finite lists.
    return f'(fun i : Fin {len(xs)} => fun j : Fin {len(xs[0])} => ({ls(xs,lambda row:ls(row,render))}[i.val]!)[j.val]!)'


def pick(weights, u):
    if not sum(weights):
        return None
    r=u*sum(weights)
    return next((i for i in range(len(weights)) if sum(weights[:i])<=r<sum(weights[:i+1])),None)


def append_cases(add):
    # Continuous density MH decision at the supplied candidate (not a
    # claim to test a complete proposal-generator implementation).
    for a,b,c,d in ((1,1,1,1),(3,2,F(2,3),F(1,2)),(1,1,0,1),(1,0,1,1),(0,1,1,1),(2,3,F(1,2),F(1,3))):
        for u in (F(0),F(1,4),F(1,2),F(3,4)):
            decision=a*c>0 and u*a*c<b*d
            add('ContinuousMH','boxDensityTransition',{'current':7,'candidate':11,'target':[a,b],'proposal':[c,d],'uniform':u},11 if decision else 7,
                f'boxDensityTransition (7 : Nat) 11 {point(a)} {point(b)} {point(c)} {point(d)} {point(u)} == some {11 if decision else 7}')
    for boxes in (((0,1),(1,1),(1,1),(1,1),(F(1,2),F(1,2))),((1,1),(0,1),(1,1),(1,1),(F(1,2),F(1,2))),((1,1),(1,1),(1,1),(0,1),(F(1,2),F(1,2)))):
        add('ContinuousMH','boxDensityTransition',{'current':7,'candidate':11,'bounds':boxes},None,
            f'(boxDensityTransition (7 : Nat) 11 {" ".join(interval(*v) for v in boxes)}).isNone')
    # Rational rank table, exact independently computed common denominators,
    # every proposal rank and acceptance boundaries for each selected cell.
    Q=[[F(1,2),F(1,2)],[F(1,3),F(2,3)]]; D=prod(x.denominator for row in Q for x in row)
    cells=[[int(v*D) for v in row] for row in Q]
    add('RationalMH','rationalProposalInteger',{'proposal':Q},{'total':D,'cells':cells},
        f'let m := rationalProposalInteger proposal; m.total == {D} && List.ofFn (fun i => List.ofFn (m.mass i)) == {ls(cells,ls)}')
    for weights,x in product(([F(1,2),F(3,2)],[F(0),F(1,3)],[F(2,3),F(1,2)]),range(2)):
        W=prod(v.denominator for v in weights); sw=[int(v*W) for v in weights]
        for candidate in range(2):
            a=sw[x]*cells[x][candidate]; b=sw[candidate]*cells[candidate][x]
            pr=list(range(sum(cells[x][:candidate]),sum(cells[x][:candidate+1])))
            for ar in sorted({0,max(0,min(a,b)-1),min(a,b),max(1,a)}):
                exp=None if ar>=max(1,a) else candidate if ar<min(a,b) else x
                add('RationalMH','checkedRationalMH',{'weights':weights,'proposal':Q,'state':x,'proposal_ranks':pr,'accept_rank':ar},[exp]*len(pr),
                    f'({ls(pr)}.map (fun r => (checkedRationalMH {vec(weights)} proposal {x} r (fun _ => {ar})).map Fin.val)) == {ls([exp]*len(pr),opt)}')
        add('RationalMH','checkedRationalMH',{'weights':weights,'proposal':Q,'state':x,'proposal_rank':D},None,
            f'(checkedRationalMH {vec(weights)} proposal {x} {D} (fun _ => 0)).isNone')
    for weights in ([F(-1,2),F(1)],[F(0),F(0)]):
        add('RationalMH','checkedRationalMH',{'weights':weights,'proposal':Q,'state':0,'proposal_rank':0},None,
            f'(checkedRationalMH {vec(weights)} proposal 0 0 (fun _ => 0)).isNone')
    # Outward rounding after each sum. Exact rational sum is independent;
    # compare all permutations, including cancellation, empty and masked input.
    for bits,vals in product((0,5,12),((F(1,3),F(-2,3),F(1,3)),(F(10**8),F(-10**8),F(1,7)),(F(-1,3),F(2,7),F(3,5)))):
        for order in permutations(range(3)):
            a=[vals[i] for i in order]; total=sum(vals)
            add('Reduction','vectorSum.permuted',{'bits':bits,'values':vals,'order':order},total,
                f'containsQ (vectorSum {bits} 3 {boxvec(a)}) {q(total)}','encloses_exact_sum')
    for mask in product((False,True),repeat=3):
        vals=[F(1,3),F(-7,9),F(2,5)]; a=[v if m else F(0) for v,m in zip(vals,mask)]
        add('Reduction','vectorSum.permuted',{'bits':8,'values':vals,'active':mask},sum(a),
            f'containsQ (vectorSum 8 3 {boxvec(a)}) {q(sum(a))}','encloses_exact_sum')
    add('Reduction','vectorSum.permuted',{'bits':8,'values':[]},0,'containsQ (vectorSum 8 0 (fun i => Fin.elim0 i)) 0','encloses_exact_sum')
    # Complete small finite reroot tables, not merely a sampled root.
    for member in (((True,True),(True,True)),((True,False),(False,True)),((True,True),(False,True))):
        for weights in ((1,2),(0,1),(-1,2)):
            for a,b in product((F(0),F(1,2),F(1)),repeat=2):
                mass=((a,1-a),(b,1-b))
                valid=(all(v>=0 for v in weights) and all(sum(weights[x] for x in range(2) if member[t][x])>0 for t in range(2)) and
                       all(member[t][x] or mass[x][t]==0 for t in range(2) for x in range(2)) and
                       all(not (member[t][0] and member[t][1]) or mass[0][t]==mass[1][t] for t in range(2)))
                add('Reroot','rerootCheck',{'member_tree_by_state':member,'weights':weights,'mass_state_by_tree':mass},valid,
                    f'rerootCheck {finite_matrix(member,boolean)} {vec(weights)} {finite_matrix(mass)} == {boolean(valid)}')
    # Recursively checked stopped block, including short-circuit and
    # unresolved descendants. Independent Python traverses dyadic ancestors.
    for mode in ('all','rootStop','leftStop','leftUnknown','rootUnknown'):
        def test(d,k):
            if mode=='rootStop' and d==2: return False
            if mode=='leftStop' and d==1 and k==0: return False
            if mode=='leftUnknown' and d==1 and k==0: return None
            if mode=='rootUnknown' and d==2: return None
            return True
        def admissible(d,k):
            if not d: return True
            t=test(d,k)
            if t is not True: return t
            t=admissible(d-1,2*k)
            return admissible(d-1,2*k+1) if t is True else t
        for i in range(4):
            depth=0
            for d in (1,2):
                ok=admissible(d,i//2**d)
                if ok is None: depth=None; break
                if not ok: break
                depth=d
            check={'all':'fun _ _ => some true','rootStop':'fun d _ => some (d != 2)','leftStop':'fun d k => some (!(d == 1 && k == 0))','leftUnknown':'fun d k => if d == 1 && k == 0 then none else some true','rootUnknown':'fun d _ => if d == 2 then none else some true'}[mode]
            add('Reroot','checkedGrow',{'depth_limit':2,'root':i,'node_policy':mode},depth,f'checkedGrow ({check}) {i} 2 == {opt(depth)}')
            w=[1,0,2,1]
            expanded=[] if depth is None else [j for j in range(4) if j//2**depth==i//2**depth for _ in range(w[j])]
            exp=expanded+[None]*(5-len(expanded))
            add('Reroot','checkedStoppedSelect',{'depth_limit':2,'root':i,'node_policy':mode,'weights':w,'ranks':list(range(5))},exp,
                f'((List.range 5).map (checkedStoppedSelect (D:=2) ({check}) {vec(w,str)} {i})) == {ls(exp,opt)}')
    # Independent analytic derivatives of one mixed quartic/cubic model.
    # Potential Hessian/third derivative signs differ from log-density
    # gradient and HVP. Verify every coordinate, not just diagonal terms.
    for x,y in product((F(-2),F(0),F(3,2)),(F(-1),F(0),F(2,3))):
        V=x**4/4+y**4/4+x*x*y+2*x*y+y*y/2
        G=[-(x**3+2*x*y+2*y),-(y**3+x*x+2*x+y)]
        H=[[3*x*x+2*y,2*x+2],[2*x+2,3*y*y+1]]
        T=[[[6*x,2],[2,0]],[[2,0],[0,6*y]]]
        actual=f'let b := coupledDerivativeBox potential {boxvec([x,y])}; '
        actual+=f'ends b.potential == ({q(V)},{q(V)}) && '
        actual+=' && '.join(f'ends (b.gradient {i}) == ({q(G[i])},{q(G[i])})' for i in range(2))+' && '
        actual+=' && '.join(f'ends (b.hessian {i} {j}) == ({q(H[i][j])},{q(H[i][j])})' for i,j in product(range(2),repeat=2))+' && '
        actual+=' && '.join(f'ends (b.third {i} {j} {k}) == ({q(T[i][j][k])},{q(T[i][j][k])})' for i,j,k in product(range(2),repeat=3))
        add('Coupled','coupledDerivativeBox',{'position':[x,y],'potential':'mixed_quartic'},{'potential':V,'log_gradient':G,'potential_hessian':H,'potential_third':T},actual)
        v=[F(2),F(-1)]; hv=[-sum(H[i][j]*v[j] for j in range(2)) for i in range(2)]
        add('Coupled','coupledHessianVectorBox',{'position':[x,y],'direction':v},hv,
            'let b := coupledHessianVectorBox 14 potential '+boxvec([x,y])+' '+boxvec(v)+'; '+' && '.join(f'containsQ (b {i}) {q(hv[i])}' for i in range(2)),'encloses')
    for x in ([0,0],[1,1],[-1,3]):
        # F(x,y)=(1+y/4, -1+x/4), exact root (4/5,-4/5).
        fx=[1+F(x[1],4),-1+F(x[0],4)]
        add('Coupled','vectorRootBox',{'iterate':x,'map_at_iterate':fx,'contraction':F(1,4)},[F(4,5),F(-4,5)],
            f'(vectorRootBox {vec(x)} (1/4) {boxvec(fx)}).any (fun b => containsQ (b 0) (4/5) && containsQ (b 1) (-4/5))','encloses')
    for c in (-1,1,2):
        add('Coupled','vectorRootBox',{'iterate':[0,0],'map_at_iterate':[1,1],'contraction':c},None,
            f'(vectorRootBox {vec([0,0])} {q(c)} {boxvec([1,1])}).isNone')
    # Independent explicit inverse-BFGS update in chronological order.
    # Reference history is newest first, so reverse for the matrix update.
    def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    for pairs in ([],[([1,0],[2,1])],[([1,1],[2,3]),([1,0],[2,1])],[([0,1],[0,0])],[([1,0],[-1,0])]):
        for g in ([1,-2],[F(1,3),F(2,7)]):
            H=[[F(1),F(0)],[F(0),F(1)]]; result=None; valid=True
            for a,b in reversed(pairs):
                curv=sum(x*y for x,y in zip(a,b))
                if curv<=0: valid=False; break
                rho=1/F(curv); A=[[F(i==j)-rho*a[i]*b[j] for j in range(2)] for i in range(2)]
                H=mm(mm(A,H),list(map(list,zip(*A))))
                H=[[H[i][j]+rho*a[i]*a[j] for j in range(2)] for i in range(2)]
            if valid: result=[sum(H[i][j]*g[j] for j in range(2)) for i in range(2)]
            hist=ls(pairs,lambda c:f'({{s := {boxvec(c[0])}, y := {boxvec(c[1])}}} : Correction (IVec 2))')
            for bits in (8,16):
                expr=f'(boxLBFGS {bits} {point(1)} {hist} {boxvec(g)})'
                expr+= '.isNone' if result is None else '.any (fun b => '+' && '.join(f'containsQ (b {i}) {q(result[i])}' for i in range(2))+')'
                add('LBFGS','boxLBFGS',{'bits':bits,'gamma':1,'newest_first_pairs':pairs,'gradient':g},result,expr,'option_encloses')
    for k,rate in product((0,1,4,10),(F(1,4),F(1,2))):
        a=[1,2]; c=[1,-1]; x=[5,3]; exp=[c[i]+(1-rate*a[i])**k*(x[i]-c[i]) for i in range(2)]
        add('LBFGS','diagonalRun',{'iterations':k,'rate':rate,'curvature':a,'center':c,'start':x},exp,
            f'List.ofFn (diagonalRun {q(rate)} {vec(a)} {vec(c)} {k} {vec(x)}) == {ls(exp,q)}')
    for start in ([4,-2],[-3,1],[0,0]):
        for n in (0,1,5):
            expr=f'let s := runSteps (lbfgsStep 16 3 1 0 (1/4) [1,1/2,1/4,1/8] diagEval diagGrad) {n} ⟨{vec(start)},[]⟩; (diagEval s.position).hi <= {q(start[0]**2+2*start[1]**2)} && s.history.length <= 3'
            add('LBFGS','runSteps',{'model':'diagonal','start':start,'iterations':n},'nonincreasing_objective_and_bounded_history',expr,'invariant')
    for start in ([1,1],[-1,1],[0,0]):
        expr=f'let s := runSteps (lbfgsStep 20 3 1 0 (1/4) [1,1/2,1/4,1/8,1/16,1/32,1/64,1/128,1/256,1/512,1/1024,1/2048] rosenEval rosenGrad) 3 ⟨{vec(start)},[]⟩; (rosenEval s.position).hi <= {q((1-start[0])**2+100*(start[1]-start[0]**2)**2)} && s.history.length <= 3'
        add('LBFGS','runSteps',{'model':'Rosenbrock','start':start,'iterations':3},'nonincreasing_objective_and_bounded_history',expr,'invariant')
    # Full bounded quadratic HMC position runner with accepted and rejected
    # transitions. Independently prove decision margin using simple exact
    # bounds: log(1/4)<-1 and log(1/2)>-1.
    for eps,start,draws in ((F(1,2),F(0),[(1,F(1,4)),(-1,F(1,4)),(2,F(1,4))]),(F(2),F(0),[(4,F(1,2)),(0,F(1,4))]),(F(1,2),F(2),[])):
        x=start
        for p,u in draws:
            ph=p-eps*x/2; y=x+eps*ph; py=ph-eps*y/2; delta=(x*x+p*p-y*y-py*py)/2
            if u==F(1,4): assert delta>=-1; x=y
            else: assert delta < -1
        tape=ls(draws,lambda t:f'(draw {q(t[0])} {q(t[1])})')
        run=f'boxPositionRun (config {q(eps)}) 18 1 12 1 20'
        add('HMCRun','boxPositionRun',{'step':eps,'start':start,'draws':draws,'steps_per_draw':1},x,
            f'({run} {tape} (start {q(start)})).any (fun b => containsQ (b 0) {q(x)})','encloses')
        if draws:
            pre=ls(draws[:1],lambda t:f'(draw {q(t[0])} {q(t[1])})'); post=ls(draws[1:],lambda t:f'(draw {q(t[0])} {q(t[1])})')
            add('HMCRun','boxPositionRun.split',{'step':eps,'start':start,'draws':draws,'split':1},x,
                f'let a := {run} {tape} (start {q(start)}); let b := ({run} {pre} (start {q(start)})).bind ({run} {post}); (a.map (fun v => ((v 0).lo,(v 0).hi))) == (b.map (fun v => ((v 0).lo,(v 0).hi))) && b.any (fun v => containsQ (v 0) {q(x)})','same_successful_enclosure')
    add('HMCRun','boxPositionRun',{'step':F(1,2),'start':0,'draws':[(1,F(1,4)),(0,0)]},None,'(boxPositionRun (config (1/2)) 18 1 12 1 20 [draw 1 (1/4),draw 0 0] (start 0)).isNone')
    # A full stochasticRun using actual model-specific update APIs, not a
    # synthetic state-add function. Balanced noise at unit scale leaves
    # log-scales and strict lower entries at their Gaussian optimum.
    for eta in (F(1,4),F(1,2)):
        for n in (0,1,3,6):
            tape=[eta]*n; exp=2*(1-eta)**n
            add('VIRun','stochasticRun.meanField',{'model':'standard_normal','location':2,'log_scale':0,'noise':[-1,1],'steps':tape},[exp,0],
                f'(stochasticRun mfUpdate {ls(tape,q)} (mf 2)).any (fun s => s.location 0 == {q(exp)} && s.logScale 0 == 0)')
            add('VIRun','stochasticRun.fullRank',{'model':'standard_normal_2d','location':[2,-1],'log_diagonal':[0,0],'lower':0,'noise':[[-1,-1],[1,-1],[-1,1],[1,1]],'steps':tape},[exp,-exp/2],
                f'(stochasticRun frUpdate {ls(tape,q)} (fr 2 (-1))).any (fun s => s.location 0 == {q(exp)} && s.location 1 == {q(-exp/2)} && s.logDiagonal 0 == 0 && s.logDiagonal 1 == 0 && s.strictLower 1 0 == 0)')
    add('VIRun','stochasticRun.meanField',{'model':'standard_normal','location':2,'steps':[F(1,4),F(1,4)],'second_batch':'empty'},None,
        '(stochasticRun (fun s (good : Bool) => if good then mfUpdate s (1/4) else meanFieldStep 18 12 1 (1/4) (1/65536) s (fun j : Fin 0 => Fin.elim0 j) grad) [true,false] (mf 2)).isNone')
    # Exact two-stage HMM Feynman-Kac mixture with fixed dyadic draw
    # strata. 64 first-stage pairs cover the law of [1/8,7/8] exactly.
    # Stage B has identity mutation, weights [2,1]. Check individual paths
    # and independent exact mean evidence 9/4; no empirical tolerance.
    strata=[F(2*i+1,16) for i in range(8)]; all_e=[]
    for u in product(strata,repeat=2):
        pop=[pick([F(1,2),F(7,2)],x) for x in u]
        w=[sum((2 if x==0 else 1) for x in pop if x==i) for i in range(2)]
        final=[pick(w,F(1,4)),pick(w,F(3,4))]; e=F(sum(w)); all_e.append(e)
        add('SMCRun','boxRealRun',{'initial_population':[0,1],'first_stage_uniform':u,'second_stage_uniform':[F(1,4),F(3,4)],'stages':'hmm_two_stage'}, {'population':final,'evidence':e},
            f'(boxRealRun 16 [(stageA,{boxvec(u)}),(stageB,{boxvec([F(1,4),F(3,4)])})] initial).any (fun s => List.ofFn (fun i => (s.pop i).val) == {ls(final)} && containsQ s.evidence {q(e)})','population_and_evidence_enclosure')
    assert sum(all_e)/len(all_e)==F(9,4)
    add('SMCRun','boxRealRun',{'initial_population':[0,1],'stages':[]},{'population':[0,1],'evidence':1},'(boxRealRun 16 [] initial).any (fun s => List.ofFn (fun i => (s.pop i).val) == [0,1] && containsQ s.evidence 1)')
    add('SMCRun','boxRealRun',{'initial_population':[0,1],'stages':['extinction']},{'evidence':0},'(boxRealRun 16 [(extinctStage,fun _ => RatInterval.point (1/2))] initial).any (fun s => containsQ s.evidence 0)')
    add('SMCRun','boxRealRun',{'initial_population':[0,1],'stages':['stageA'],'uniform_bounds':[0,1]},None,f'(boxRealRun 16 [(stageA,fun _ => {interval(0,1)})] initial).isNone')
    for a,b in product(range(3),repeat=2):
        ancestors=[a,b]
        for ms in ((0,0),(0,1),(1,0),(1,1),(2,0)):
            exp=[]
            for r,s in zip(ancestors,ms):
                exp.append(None if s>=2 else s if r==0 else 1)
            expected=None if None in exp else exp
            add('SMCRun','particleBatch',{'initial_population':[0,1],'ancestor_weights':[1,2],'mutation_cells':[[1,1],[0,2]],'ancestor_ranks':ancestors,'mutation_ranks':ms},expected,
                f'(particleBatch anc mutateQ (fun i => i) {vec(ancestors,str)} {vec(ms,str)}).map (fun s => List.ofFn (fun i => (s i).val)) == {opt(expected,ls)}')


# Additional tests for actual reference convergence APIs and explicit terminal
# outcomes. Keep these separate so the audit can identify expensive imports.
HELPERS.update({
    'RawTape': '''def good (sign : Bool) : GaussianDraw RatInterval := ⟨sign,RatInterval.point (1/2),RatInterval.point (1/2)⟩
def bad : GaussianDraw RatInterval := ⟨false,RatInterval.point 1,RatInterval.point 1⟩
def unknown : GaussianDraw RatInterval := ⟨false,⟨0,1,by decide⟩,RatInterval.point (1/2)⟩
def outcome (o : Option (Option RatInterval)) : Nat := match o with
  | none => 0
  | some none => 1
  | some (some _) => 2
''',
    'Adaptive': '''def init : ContinuousBoxState Nat 2 := (fun i => i.val,RatInterval.point 1)
def weights (a : Fin 2 → Nat) (i : Fin 2) : RatInterval := RatInterval.point (if a i = 0 then 1 else 3)
def exactDraws : Fin 2 → RatInterval := fun i => RatInterval.point (if i = 0 then 1/8 else 7/8)
def base : ContinuousBoxInput Nat 2 := ⟨weights,exactDraws,fun a _ i => some (a i)⟩
def extinct : ContinuousBoxInput Nat 2 := {base with weights := fun _ _ => RatInterval.point 0}
def unclear : ContinuousBoxInput Nat 2 := {base with uniforms := fun _ => ⟨0,1,by decide⟩}
def stateOK (s : ContinuousBoxState Nat 2) (xs : List Nat) (z : ℚ) : Bool :=
  List.ofFn s.1 == xs && s.2.lo <= z && z <= s.2.hi
def retry (p : Nat) : AdaptiveBoxStage Nat 2 := fixedFilterBox (if p < 8 then unclear else base)
''',
    'Stationarity': '''def exactEval (x : QPoint 1) : RatInterval := RatInterval.point (x 0*x 0)
def exactGrad (x : QPoint 1) : IVec 1 := fun i => RatInterval.point (2*x i)
def wideGrad (_ : QPoint 1) : IVec 1 := fun _ => ⟨-10,10,by decide⟩
def cfg (p : Nat) : SafeguardedConfig := ⟨p,3,1,1/16,1/4,[],1/64,2,1/2⟩
def init (x : ℚ) : LBFGSState 1 := ⟨fun _ => x,[]⟩
def observed (o : StationarityOutcome 1) : Nat × ℚ × Nat := match o with
  | .stationary s => (0,s.position 0,s.history.length)
  | .unresolved s => (1,s.position 0,s.history.length)
  | .exhausted s => (2,s.position 0,s.history.length)
''',
    'Spectral': '''def containsQ (b : RatInterval) (x : ℚ) : Bool := decide (b.lo ≤ x ∧ x ≤ b.hi)
def U : RatMat 2 := rationalRotation 0 1 (1/2)
def zeroH : BoxMat 2 := fun _ _ => RatInterval.point 0
''',
})


def append_completion_cases(add):
    # Prefix intervals are coherent on every small dyadic boundary.
    for n in range(1,5):
        for k in range(2**n):
            lo,hi=F(k,2**n),F(k+1,2**n)
            add('RawTape','uniformCell.nested',{'bits':n,'rank':k,'child_ranks':[2*k,2*k+1]},[lo,hi],
                f'let b := uniformCell {n} {k}; let l := uniformCell {n+1} {2*k}; let r := uniformCell {n+1} {2*k+1}; b.lo == {q(lo)} && b.hi == {q(hi)} && l.lo == b.lo && l.hi == r.lo && r.hi == b.hi && l.width == b.width/2 && r.width == b.width/2')
    for tape,status in (([],1),(['bad'],1),(['bad','good false'],2),(['unknown','good false'],0),(['good false','unknown'],2),(['bad','unknown'],0),(['good true','good false'],2)):
        text=ls(tape,lambda v:'('+v+')')
        add('RawTape','gaussianSeriesRunBox',{'tape':tape,'terms':12},status,
            f'outcome (gaussianSeriesRunBox 12 {text}) == {status}')
    for n in (4,8,12,16):
        # Independent exact bound for log(2), using 1/3 and the geometric
        # series tail. Enclosure must overlap it and shrink at the next n.
        t=F(1,3); mid=2*sum(t**(2*j+1)/F(2*j+1) for j in range(n)); err=2*t**(2*n+1)/(1-t*t)
        add('RawTape','gaussianSeriesRunBox.tightening',{'tape':['good false'],'terms':n},[mid-err,mid+err],
            f'(gaussianSeriesRunBox {n} [good false]).any (fun o => o.any (fun b => b.lo <= {q(mid+err)} && {q(mid-err)} <= b.hi && b.width <= {q(2*err)}))','overlap_and_width')
    for d,tape,status in ((0,'bad',2),(1,'bad',1),(2,'bad',1),(2,'unknown',0),(2,'good false',2)):
        add('RawTape','gaussianSeriesStandardBox',{'dimension':d,'coordinate_tape':tape,'terms':12},status,
            f'(match gaussianSeriesStandardBox (d:={d}) 12 (fun _ => [({tape})]) with | none => 0 | some none => 1 | some (some _) => 2) == ({status} : Nat)')
    add('RawTape','gaussianSeriesStandardBox',{'coordinate_tapes':[['bad'],['unknown']]},0,'(gaussianSeriesStandardBox (d:=2) 12 (fun i => if i = 0 then [bad] else [unknown])).isNone')

    # Adaptive branch selection is evaluated before mutation. Failed
    # arithmetic and genuine extinction must stay different outcomes.
    for flag,alt,result in (('some false','none','update'),('some true','none','skip'),('some true','some extinct','extinct'),('none','none','unresolved'),('some true','some base','update'),('some false','some extinct','update')):
        state='[0,1] 2' if result=='update' else '[0,1] 1'
        e=f'(adaptiveBoxRun 16 [⟨fun _ => {flag},base,{alt}⟩] init)'
        if result=='extinct': e+='.any Option.isNone'
        elif result=='unresolved': e+='.isNone'
        else: e+=f'.any (fun o => o.any (fun s => stateOK s {state}))'
        add('Adaptive','adaptiveBoxRun',{'choice':flag,'alternative':alt,'initial_population':[0,1],'weights':[1,3]},result,e)
    add('Adaptive','adaptiveBoxRun',{'stages':['extinct','unknown']},'extinct', '(adaptiveBoxRun 16 [fixedFilterBox extinct,fixedFilterBox unclear] init).any Option.isNone')
    for ps in ([],[4],[4,8,12],[12,4],[8]):
        first=next((p for p in ps if p>=8),None)
        e=f'(adaptivePrecisionRun [retry] (fun _ => init) {ls(ps)})'
        e+= '.isNone' if first is None else f'.any (fun r => r.1 == {first} && r.2.any (fun s => stateOK s [0,1] 2))'
        add('Adaptive','adaptivePrecisionRun',{'precisions':ps,'uniforms':'fixed','low_precision':'unresolved'},first,e)
    # Exact independent ESS arithmetic. No numerical tie is passed off as
    # an admissible jump unless the exact ESS meets the stated threshold.
    for weights,K,t in product(([1,1],[1,2],[0,0]),(1,3,5),(F(1),F(3,2),F(2))):
        jumps=[d for d in range(K,0,-1) if sum(w**d for w in weights)**2>=t*sum(w**(2*d) for w in weights)] if sum(weights)>0 else []
        d=jumps[0] if jumps else None
        plan=None if d is None else [d]*(K//d)+([K%d] if K%d else [])
        add('Adaptive','guardedAnnealPlan',{'weights':weights,'target_grid':K,'ess_threshold':t},plan,
            f'guardedAnnealPlan 32 2 {K} {q(t)} {boxvec(weights)} == some {opt(plan,ls)}')
    # Distinct fixed pilot schedule and production stages; exact evidence
    # factors for this identity-mutation model. The same tape is retried.
    add('Adaptive','annealProductionPrecision',{'schedule':[1,2],'precisions':[4,8],'base_weights':[1,3],'uniforms':[F(1,8),F(7,8)]},10,
        '(annealProductionPrecision (fun p _ _ => if p < 8 then unclear else base) [1,2] (fun _ => init) [4,8]).any (fun r => r.1 == 8 && r.2.any (fun s => stateOK s [1,1] 10))')
    # For schedule [1,2], first population [0,1], second weighted by
    # [1,9] so both draws select lane 1, evidence (2)*(5)=10.
    add('Adaptive','bootstrapBoxPrecision',{'transition_stages':1,'precisions':[4,8],'weights':[1,3],'terminal_weights':[2,1]},3,
        '(bootstrapBoxPrecision [fun p => if p < 8 then unclear else base] (fun _ a i => RatInterval.point (if a i = 0 then 2 else 1)) (fun _ => exactDraws) (fun _ => init) [4,8]).any (fun r => r.1 == 8 && r.2.any (fun s => stateOK s [0,1] 3))')
    # Guarded optimizer terminal state, not just a nonincrease check.
    for x,budgets,wide,status,position in ((0,[[8]],False,0,0),(2,[],False,2,2),(2,[[8]],False,2,0),(2,[[8],[8]],False,0,0),(2,[[]],False,1,2),(2,[[8,16]],True,1,2)):
        g='wideGrad' if wide else 'exactGrad'
        add('Stationarity','runStationarity',{'position':x,'budgets':budgets,'wide_gradient':wide,'rescue_step':F(1,2)},[status,position,0],
            f'observed (runStationarity (fun p => toleranceStep (cfg p) exactEval {g}) {ls(budgets,ls)} (init {q(x)})) == ({status},{q(position)},0)')
    add('Stationarity','runStationarity',{'position':2,'budgets':[[4,8],[8]],'gradient':'tighten'},[0,0,0],
        'observed (runStationarity (fun p => toleranceStep (cfg p) exactEval (if p < 8 then wideGrad else exactGrad)) [[4,8],[8]] (init 2)) == (0,0,0)')

    # Rotated, repeated and near-crossing eigenvalues: generate exact
    # 2x2 matrices from independent rational basis algebra.
    for a,b in ((1,1),(-1,1),(0,0),(F(1,1024),F(-1,1024)),(1,F(1,1024)),(2,5)):
        U=[[F(3,5),F(-4,5)],[F(4,5),F(3,5)]]
        A=[[sum(U[i][k]*[a,b][k]*U[j][k] for k in range(2)) for j in range(2)] for i in range(2)]
        mat=f'(Matrix.of {finite_matrix(A)})'; bx=f'(pointMatrix {mat})'; spec=vec([a,b])
        add('Spectral','rationalSpectralCheck',{'matrix':A,'eigenvalues':[a,b],'basis':U},True,
            f'rationalSpectralCheck {mat} U {spec}')
        add('Spectral','spectralResidualCheck',{'matrix':A,'eigenvalues':[a,b],'basis':U,'radius':0},True,
            f'spectralResidualCheck {bx} U {spec} 0')
        add('Spectral','spectralResidualCheck',{'matrix':A,'eigenvalues':[a+1,b],'basis':U,'radius':0},False,
            f'!spectralResidualCheck {bx} U {vec([a+1,b])} 0')
        add('Spectral','wholeBoxSpectralCandidate',{'matrix':A,'rotations':[]},'checked_residual',
            f'let c := wholeBoxSpectralCandidate {bx} []; spectralResidualCheck {bx} c.basis c.values c.radius','certificate')
    for A in ([[2,1],[1,1]],[[1,0],[0,F(1,1024)]],[[1,1],[1,1]],[[0,1],[1,0]]):
        det=A[0][0]*A[1][1]-A[0][1]*A[1][0]
        mat=f'(Matrix.of {finite_matrix(A)})'; bx=f'(pointMatrix {mat})'
        add('Spectral','determinantBox',{'matrix':A},det,f'containsQ (determinantBox 24 2 {bx}) {q(det)}','encloses')
        if det<=0:
            add('Spectral','inverseLogdetBox',{'matrix':A},None,f'(inverseLogdetBox 24 16 4 24 {bx}).isNone')
        elif det==1:
            inv=[[F(A[1][1],det),F(-A[0][1],det)],[F(-A[1][0],det),F(A[0][0],det)]]
            exp=' && '.join(f'containsQ (out.1 {i} {j}) {q(inv[i][j])}' for i,j in product(range(2),repeat=2))
            add('Spectral','inverseLogdetBox',{'matrix':A},{'inverse':inv,'logdet':0},f'(inverseLogdetBox 24 16 4 24 {bx}).any (fun out => {exp} && containsQ out.2 0)','encloses')
    add('Spectral','refinedDenseMetricBox',{'matrix':[[0,0],[0,0]],'alpha':1},{'metric':[[1,0],[0,1]]},
        '(refinedDenseMetricBox 16 12 1 1 zeroH ⟨U,fun _ => 0,0⟩).any (fun b => containsQ (b 0 0) 1 && containsQ (b 1 1) 1 && containsQ (b 0 1) 0 && containsQ (b 1 0) 0)','encloses')
    add('Spectral','refinedDenseMetricBox',{'matrix':[[0,0],[0,0]],'alpha':1,'invalid_eigenvalues':[1,1]},None,
        '(refinedDenseMetricBox 16 12 1 1 zeroH ⟨U,fun _ => 1,0⟩).isNone')
