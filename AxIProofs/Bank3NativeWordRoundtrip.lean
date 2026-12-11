import AxiomInfer.Numerics.Word64
set_option autoImplicit false
set_option maxHeartbeats 2000000
open scoped BigOperators
namespace AxiomInfer.Bank3



theorem bank3_native_word_roundtrip (w : Int64) : AxiomInfer.Numerics.narrow64 w.toInt = some w := by
  have hf : AxiomInfer.Numerics.fits64 w.toInt := ⟨Int64.le_toInt w,Int64.toInt_lt w⟩
  unfold AxiomInfer.Numerics.narrow64
  simp only [hf, ite_true]
  congr 1
  exact Int64.toInt_inj.mp (Int64.toInt_ofInt_of_le hf.1 hf.2)

end AxiomInfer.Bank3
