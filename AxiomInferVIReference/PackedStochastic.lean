import AxiomInferVIReference.EagerStochastic

set_option autoImplicit false
namespace AxiomInfer.VIReference
open AxiomInfer.Numerics AxiomInfer.Variational

/-- Unlike a function-returning cache, a Vector is first-order data. Lean's
compiler may eta-expand `Fin n → A` results across a let, rebuilding an
array on every lookup. Keep the materialized array as an explicit value.
Vector's length proof rules out default or unchecked indexing. -/
@[noinline] def pack {A : Type*} {n : Nat} (f : Fin n → A) : Vector A n :=
  Vector.ofFn f

@[simp]
theorem pack_get {A : Type*} {n : Nat} (f : Fin n → A) :
    (pack f).get = f := by
  funext i
  simp [pack,Vector.get]
  apply congrArg f
  apply Fin.ext
  rfl

@[noinline] def packMatrix {A : Type*} {n m : Nat} (f : Fin n → Fin m → A) : Vector (Vector A m) n :=
  pack (fun i => pack (f i))

def matrixGet {A : Type*} {n m : Nat} (a : Vector (Vector A m) n) (i : Fin n) (j : Fin m) : A :=
  (a.get i).get j

@[simp]
theorem pack_matrix_get {A : Type*} {n m : Nat} (f : Fin n → Fin m → A) :
    matrixGet (packMatrix f) = f := by
  funext i j
  simp [packMatrix,matrixGet]

/-- Cache the Option values before the all-or-nothing scan. The successful
result is also data, never a delayed function-returning cache. -/
@[noinline] def packedGather {A : Type*} {n : Nat} (f : Fin n → Option A) : Option (Vector A n) :=
  let a := pack f
  (HMC.gatherOptions a.get).map pack

@[simp]
theorem packed_gather_eq {A : Type*} {n : Nat} (f : Fin n → Option A) :
    packedGather f = (HMC.gatherOptions f).map pack := by
  simp [packedGather]

/-- The scan is unchanged by a total representation change, including the
empty batch and failure at any coordinate. -/
theorem gather_map_eq {A B : Type*} {n : Nat} (f : Fin n → Option A) (g : A → B) :
    HMC.gatherOptions (fun i => (f i).map g) =
      (HMC.gatherOptions f).map (fun a i => g (a i)) := by
  cases h : HMC.gatherOptions f with
  | none =>
    cases hm : HMC.gatherOptions (fun i => (f i).map g) with
    | none => rfl
    | some a =>
      have ha := (HMC.gather_options_some (fun i => (f i).map g) a).mp hm
      have hs : ∀ i, (f i).isSome := by
        intro i
        specialize ha i
        cases hi : f i with
        | none => simp [hi] at ha
        | some v => simp
      simp [HMC.gatherOptions,hs] at h
  | some a =>
    have ha := (HMC.gather_options_some f a).mp h
    apply (HMC.gather_options_some (fun i => (f i).map g) (fun i => g (a i))).mpr
    intro i
    simp [ha i]

def packedScale {d : Nat} (s : Point d) (terms parts : Nat) : Option (Vector RatInterval d) :=
  packedGather (fun i => expEnclose (s i) terms parts)

@[simp]
theorem packed_scale_eq {d : Nat} (s : Point d) (terms parts : Nat) :
    packedScale s terms parts = (scaleBoxes s terms parts).map pack := by
  simp only [packedScale,packed_gather_eq]
  rfl

abbrev PackedBox (d : Nat) := Vector RatInterval d
abbrev PackedMFGradient (d : Nat) := PackedBox d × PackedBox d
abbrev PackedFRGradient (d : Nat) := FullRankGradient (PackedBox d) (Vector (PackedBox d) d)

def packMFGradient {d : Nat} (g : Box d × Box d) : PackedMFGradient d :=
  (pack g.1,pack g.2)

def packFRGradient {d : Nat} (g : FullRankGradient (Box d) (Fin d → Fin d → RatInterval)) : PackedFRGradient d :=
  ⟨pack g.location,pack g.logDiagonal,packMatrix g.strictLower⟩

@[noinline] def packedMFGradient {d : Nat} (p terms parts : Nat) (mu s : Point d) (noise : Box d)
    (G : Box d → Box d) : Option (PackedMFGradient d) := do
  let sigma ← packedScale s terms parts
  let theta := pack (boxMeanField p (HMC.boxPoint mu) sigma.get noise)
  let g := pack (G theta.get)
  return (g,pack (logScaleGradient p g.get sigma.get noise))

@[simp]
theorem packed_mf_gradient_eq {d : Nat} (p terms parts : Nat) (mu s : Point d)
    (noise : Box d) (G : Box d → Box d) :
    packedMFGradient p terms parts mu s noise G =
      (meanFieldGradientBox p terms parts mu s noise G).map packMFGradient := by
  cases h : scaleBoxes s terms parts <;>
    simp [packedMFGradient,meanFieldGradientBox,packMFGradient,h]

@[noinline] def packedFRGradient {d : Nat} (p terms parts : Nat) (mu s : Point d)
    (lower : Fin d → Point d) (noise : Box d) (G : Box d → Box d) : Option (PackedFRGradient d) := do
  let sigma ← packedScale s terms parts
  let factor := packMatrix (factorBox sigma.get lower)
  let theta := pack (boxAffine p (HMC.boxPoint mu) (matrixGet factor) noise)
  let g := pack (G theta.get)
  return ⟨g,pack (logScaleGradient p g.get sigma.get noise),packMatrix (lowerGradientBox p g.get noise)⟩

@[simp]
theorem packed_fr_gradient_eq {d : Nat} (p terms parts : Nat) (mu s : Point d)
    (lower : Fin d → Point d) (noise : Box d) (G : Box d → Box d) :
    packedFRGradient p terms parts mu s lower noise G =
      (fullRankGradientBox p terms parts mu s lower noise G).map packFRGradient := by
  cases h : scaleBoxes s terms parts <;>
    simp [packedFRGradient,fullRankGradientBox,packFRGradient,h]

@[noinline] def packedReadout {d n : Nat} (p : Nat) (tol : ℚ) (gs : Fin n → Box d) : Option (Vector ℚ d) :=
  packedGather (fun i => gradientMeanReadout p n (fun j => gs j i) tol)

@[simp]
theorem packed_readout_eq {d n : Nat} (p : Nat) (tol : ℚ) (gs : Fin n → Box d) :
    packedReadout p tol gs = (batchReadout p tol gs).map pack := by
  simp [packedReadout,batchReadout]

@[noinline] def packedUpdate {d n : Nat} (p : Nat) (eta tol : ℚ) (x : Point d) (gs : Fin n → Box d) : Option (Vector ℚ d) := do
  let g ← packedReadout p tol gs
  return pack (fun i => x i + eta * g.get i)

@[simp]
theorem packed_update_eq {d n : Nat} (p : Nat) (eta tol : ℚ) (x : Point d) (gs : Fin n → Box d) :
    packedUpdate p eta tol x gs = (stochasticUpdate p eta tol x gs).map pack := by
  cases h : batchReadout p tol gs <;> simp [packedUpdate,stochasticUpdate,h]

/-- State fields capture already materialized arrays. All expensive
intermediate batches and coordinate updates remain first-order data. -/
@[noinline] def packedMFStep {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) : Option (MeanFieldState d) := do
  if n = 0 then none else do
    let gs ← packedGather (fun j => packedMFGradient p terms parts s.location s.logScale (noise j) G)
    let mu ← packedUpdate p eta tol s.location (fun j => (gs.get j).1.get)
    let ls ← packedUpdate p eta tol s.logScale (fun j => (gs.get j).2.get)
    return ⟨mu.get,ls.get⟩

@[simp]
theorem packed_mf_step_eq {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) :
    packedMFStep p terms parts eta tol s noise G = meanFieldStep p terms parts eta tol s noise G := by
  unfold packedMFStep meanFieldStep
  by_cases hn : n = 0
  · simp [hn]
  simp only [hn,ite_false,packed_mf_gradient_eq,packed_gather_eq,gather_map_eq]
  cases hg : HMC.gatherOptions (fun j => meanFieldGradientBox p terms parts s.location s.logScale (noise j) G) with
  | none => rfl
  | some gs =>
    simp only [Option.map_some,packMFGradient,packed_update_eq]
    cases hm : stochasticUpdate p eta tol s.location (fun j => (gs j).1) <;> simp [hm]
    rename_i mu
    cases hs : stochasticUpdate p eta tol s.logScale (fun j => (gs j).2) <;> simp

@[noinline] def packedFRStep {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) : Option (FullRankState d) := do
  if n = 0 then none else do
    let gs ← packedGather (fun j => packedFRGradient p terms parts s.location s.logDiagonal s.strictLower (noise j) G)
    let mu ← packedUpdate p eta tol s.location (fun j => (gs.get j).location.get)
    let ls ← packedUpdate p eta tol s.logDiagonal (fun j => (gs.get j).logDiagonal.get)
    let low ← packedGather (fun i => packedUpdate p eta tol (s.strictLower i) (fun j => ((gs.get j).strictLower.get i).get))
    return ⟨mu.get,ls.get,matrixGet low⟩

@[simp]
theorem packed_fr_step_eq {d n : Nat} (p terms parts : Nat) (eta tol : ℚ) (s : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) :
    packedFRStep p terms parts eta tol s noise G = fullRankStep p terms parts eta tol s noise G := by
  unfold packedFRStep fullRankStep
  by_cases hn : n = 0
  · simp [hn]
  simp only [hn,ite_false,packed_fr_gradient_eq,packed_gather_eq,gather_map_eq]
  cases hg : HMC.gatherOptions (fun j => fullRankGradientBox p terms parts s.location s.logDiagonal s.strictLower (noise j) G) with
  | none => rfl
  | some gs =>
    simp only [Option.map_some,packFRGradient,packed_update_eq]
    cases hm : stochasticUpdate p eta tol s.location (fun j => (gs j).location) <;> simp [hm]
    rename_i mu
    cases hs : stochasticUpdate p eta tol s.logDiagonal (fun j => (gs j).logDiagonal) <;> simp
    rename_i ls
    cases hk : HMC.gatherOptions (fun i => stochasticUpdate p eta tol (s.strictLower i) (fun j => (gs j).strictLower i)) with
    | none => simp [gather_map_eq,packMatrix,hk]
    | some low =>
      simp [gather_map_eq,packMatrix,hk]
      exact pack_matrix_get low

theorem packed_mf_run_eq {d n : Nat} (p terms parts : Nat) (tol : ℚ) (s : MeanFieldState d)
    (noise : Fin n → Box d) (G : Box d → Box d) (etas : List ℚ) :
    stochasticRun (fun t eta => packedMFStep p terms parts eta tol t noise G) etas s =
    stochasticRun (fun t eta => meanFieldStep p terms parts eta tol t noise G) etas s := by
  apply run_equivalent
  intros; simp

theorem packed_fr_run_eq {d n : Nat} (p terms parts : Nat) (tol : ℚ) (s : FullRankState d)
    (noise : Fin n → Box d) (G : Box d → Box d) (etas : List ℚ) :
    stochasticRun (fun t eta => packedFRStep p terms parts eta tol t noise G) etas s =
    stochasticRun (fun t eta => fullRankStep p terms parts eta tol t noise G) etas s := by
  apply run_equivalent
  intros; simp
end AxiomInfer.VIReference
