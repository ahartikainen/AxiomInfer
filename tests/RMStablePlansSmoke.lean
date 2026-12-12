import AxiomInferStableProvider.Plans

set_option autoImplicit false
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Provider AxiomInfer.RMHMC

private def point (x : ℚ) : BoxVec 1 := boxPoint (fun _ => x)
private def region (lo hi : ℚ) (h : lo ≤ hi) : BoxVec 1 := fun _ => ⟨lo,hi,h⟩
private def zeroImage (_ : BoxVec 1) : Option (BoxVec 1) := some (point 0)
private def edgeImage (_ : BoxVec 1) : Option (BoxVec 1) := some (point 2)
private def noImage (_ : BoxVec 1) : Option (BoxVec 1) := none
private def zeroJ (_ : BoxVec 1) : Option (Fin 1 → Fin 1 → RatInterval) := some (fun _ _ => RatInterval.point 0)
private def unitJ (_ : BoxVec 1) : Option (Fin 1 → Fin 1 → RatInterval) := some (fun _ _ => RatInterval.point 1)
private def noJ (_ : BoxVec 1) : Option (Fin 1 → Fin 1 → RatInterval) := none
private def K := region (-2) 2 (by decide)
private def D := region (-4) 4 (by decide)
private def admission : Phase (BoxVec 1) := (region (-1) 1 (by decide),region (-1) 1 (by decide))
private def F (_ _ : BoxVec 1) : Option (BoxVec 1) := some (point 0)
private def V (_ r : BoxVec 1) : Option (BoxVec 1) := some r
private def J (_ _ : BoxVec 1) := zeroJ
#guard (makeStrictAutomaticPlan zeroImage zeroJ 2 K).isSome
#guard (makeAutomaticPlan edgeImage zeroJ 2 K).isSome
#guard (makeStrictAutomaticPlan edgeImage zeroJ 2 K).isNone
#guard (makeStrictAutomaticPlan zeroImage unitJ 2 K).isNone
#guard (makeStrictAutomaticPlan noImage zeroJ 2 K).isNone
#guard (makeStrictAutomaticPlan zeroImage noJ 2 K).isNone
#guard (makeStrictAutomaticPlan zeroImage zeroJ 2 (point 0)).isNone
#guard (makeStrictAutomaticPlan zeroImage zeroJ 2 K).map (fun p => p.contraction) == some 0
#guard (automaticUniformPlans 16 1 F V J J 2 admission K D).isSome
-- Drift must cover the whole K, not just the input momentum box.
#guard (automaticUniformPlans 16 1 F V J J 2 admission K (region (-5/2) (5/2) (by norm_num))).isNone
#guard (automaticUniformPlans 16 1 F V J J 2 admission K (region (-3) 3 (by decide))).isNone
#guard (automaticUniformPlans 16 1 F V J J 2 admission admission.2 D).isNone
#guard (searchAutomaticUniformPlans 16 1 F V J J 2 admission []).isNone
#guard (searchAutomaticUniformPlans 16 1 F V J J 2 admission [(K,admission.1),(K,D)]).isSome
#guard (searchAutomaticUniformPlans 16 1 F V J J 2 admission [(K,admission.1),(K,D)]).map
    (fun p => (p.2.domain 0).hi) == some 4
#guard (searchAutomaticUniformPlans 16 1 F V J J 2 admission [(K,D),(K,region (-5) 5 (by decide))]).map
    (fun p => (p.2.domain 0).hi) == some 4
private def emptyVec : BoxVec 0 := fun i => Fin.elim0 i
private def emptyImage (_ : BoxVec 0) : Option (BoxVec 0) := some emptyVec
private def emptyJ (_ : BoxVec 0) : Option (Fin 0 → Fin 0 → RatInterval) := some (fun i => Fin.elim0 i)
#guard (makeStrictAutomaticPlan emptyImage emptyJ 1 emptyVec).map (fun p => p.contraction) == some 0
