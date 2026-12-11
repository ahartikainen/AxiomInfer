import AxIProofs.CoupledGuardedRunDefinitions
import AxIProofs.CoupledCappedLawDefinitions
import AxIProofs.CoupledCappedRunDefinitions
import AxIProofs.CoupledCappedPositionBoxSound
import AxIProofs.CoupledCappedSearchHit

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
namespace AxiomInfer.RMHMC
open AxiomInfer.HMC AxiomInfer.Numerics AxiomInfer.Probability

theorem coupled_capped_search_sound {d k : Nat} (alpha : ℚ) (e : MultiPoly d) (eps : ℚ) (n : Nat) (ha : 0 < alpha)
    (b : StableBranch (coupledDenseForce e (alpha : ℝ)) (coupledDenseVelocity e (alpha : ℝ)) (eps : ℝ))
    (q : Vec d) (rs : Fin d → Fin k → GaussianDraw ℝ) (hr : ∀ i j, ValidGaussianDraw (rs i j)) (u : ℝ)
    (attempt : Nat → CoupledCappedAttempt d) (ps : List Nat)
    (hs : ∀ p ∈ ps, (attempt p).Sound alpha e eps b q rs u)
    (p : Nat) (out : BoxVec d) (ho : coupledCappedSearch alpha e eps n attempt ps = some (p,out)) :
    boxContains out (coupledCappedPosition e (alpha : ℝ) (eps : ℝ) b n q (rawPairs rs,u)) := by
  obtain ⟨hm,hv⟩ := coupled_capped_search_hit alpha e eps n attempt ps p out ho
  obtain ⟨hk,hd,hO,hq,hdraws,hu⟩ := hs p hm
  exact coupled_capped_position_box_sound ((attempt p).config alpha) e eps n ha b (attempt p).plan hk hd
    (attempt p).domain hO (attempt p).initial out q hq (attempt p).draws rs hr hdraws (attempt p).logUniform u hu hv

end AxiomInfer.RMHMC
