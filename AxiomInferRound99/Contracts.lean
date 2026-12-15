import AxiomInferRound99.Syntax

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 8192
namespace AxiomInfer.L4Campaign.Round99

def rankInput (b w : Nat) : State := put (put empty 1 (.word b)) 2 (.word w)
def fieldInput (xs : List Nat) : State := put empty 1 (.fields xs)

def rankReference (b w : Nat) : Result :=
  if b = 0 ∨ 2^64 < b then .invalidBound
  else if w ≥ 2^64 / b * b then .retry else .rank (w % b)

theorem cutoff_fits (b : Nat) : 2^64 / b * b < 2^128 := by
  have h := quotient_product_bound (2^64) b
  omega

theorem quotient_fits (b : Nat) : 2^64 / b < 2^128 := by
  have h := Nat.div_le_self (2^64) b
  omega

theorem narrow_rank_exact (b w : Nat) (hw : w < 2^64) : (w%b) % 2^64 = w%b :=
  cast_exact _ _ (remainder_fits_word w b 64 hw)

def rankS1 (b w : Nat) : State := put (rankInput b w) 3 (.flag (decide (2^64 < b)))
def rankS3 (b w : Nat) : State := put (put (put (rankS1 b w) 4 (.word w)) 6 (.word (2^64/b))) 7 (.pair (2^64/b*b) false)
def rankS4 (b w : Nat) : State := put (put (rankS3 b w) 5 (.word (2^64/b*b))) 8 (.flag (decide (2^64/b*b ≤ w)))
def rankS6 (b w : Nat) : State := put (put (put (rankS4 b w) 10 (.word (w%b))) 9 (.word (w%b))) 0 (.result (.rank (w%b)))

theorem rank_block0 (b w : Nat) :
    advance rankGraph 0 (rankInput b w) = some (.next (if b = 0 then 2 else 1) (rankInput b w)) := rfl

theorem rank_block1 (b w : Nat) :
    advance rankGraph 1 (rankInput b w) = some (.next (if 2^64 < b then 2 else 3) (rankS1 b w)) := by
  by_cases hb : 2^64 < b <;> simp [advance,rankGraph,lookup,steps,step,rankS1,rankInput,readWord,readFlag,compareWord,put,hb]

theorem rank_block2 (s : State) : advance rankGraph 2 s = some (.next 8 (put s 0 (.result .invalidBound))) := rfl

set_option linter.unusedSimpArgs false in
theorem rank_block3 (b w : Nat) (hz : b ≠ 0) (hw : w < 2^64) :
    advance rankGraph 3 (rankS1 b w) = some (.next 4 (rankS3 b w)) := by
  have hw128 : w < 2^128 := by omega
  have hq := quotient_fits b
  have hc := cutoff_fits b
  simp [advance,rankGraph,lookup,steps,step,rankS1,rankS3,rankInput,readWord,readPair,put,compute,hz,
    cast_exact w 128 hw128,hq, Nat.not_le.mpr hc,cast_exact _ _ hc]

theorem rank_block4 (b w : Nat) : advance rankGraph 4 (rankS3 b w) =
    some (.next (if 2^64/b*b ≤ w then 5 else 6) (rankS4 b w)) := by
  by_cases h : 2^64/b*b ≤ w <;> simp [advance,rankGraph,lookup,steps,step,rankS4,rankS3,readPair,readWord,readFlag,put,compareWord,h]

theorem rank_block5 (s : State) : advance rankGraph 5 s = some (.next 7 (put s 0 (.result .retry))) := rfl

set_option linter.unusedSimpArgs false in
theorem rank_block6 (b w : Nat) (hz : b ≠ 0) (hw : w < 2^64) :
    advance rankGraph 6 (rankS4 b w) = some (.next 7 (rankS6 b w)) := by
  have h128 : w < 2^128 := by omega
  have hr := remainder_fits_word w b 128 h128
  simp [advance,rankGraph,lookup,steps,step,rankS6,rankS4,rankS3,rankS1,rankInput,readWord,put,compute,hz,hr,narrow_rank_exact b w hw]

theorem rank_block7 (s : State) : advance rankGraph 7 s = some (.next 8 s) := rfl

theorem rank_block8 (s : State) (r : Result) : advance rankGraph 8 (put s 0 (.result r)) = some (.done r) := rfl

theorem rank_block8_rankS6 (b w : Nat) : advance rankGraph 8 (rankS6 b w) = some (.done (.rank (w%b))) := rfl

set_option linter.unusedSimpArgs false in
theorem rank_graph_exec (b w : Nat) (hw : w < 2^64) :
    run rankGraph (rankInput b w) = some (rankReference b w) := by
  by_cases hz : b = 0
  · simp [run,execute,rank_block0,rank_block2,rank_block8,rankReference,hz]
  · by_cases hb : 2^64 < b
    · simp [run,execute,rank_block0,rank_block1,rank_block2,rank_block8,rankReference,hz,hb]
    · by_cases hr : 2^64/b*b ≤ w
      · simp [run,execute,rank_block0,rank_block1,rank_block3 b w hz hw,rank_block4,rank_block5,rank_block7,rank_block8,rankReference,hz,hb,hr]
      · simp [run,execute,rank_block0,rank_block1,rank_block3 b w hz hw,rank_block4,rank_block6 b w hz hw,rank_block7,rank_block8_rankS6,rankReference,hz,hb,hr]

def packed (chain purpose : Nat) : Nat := chain * 2^32 + purpose

theorem packed_fits (chain purpose : Nat) (hc : chain < 2^32) (hp : purpose < 2^32) :
    packed chain purpose < 2^64 := by
  unfold packed
  omega

theorem chain_product_fits (chain : Nat) (hc : chain < 2^32) : chain * 2^32 < 2^64 := by omega

theorem chain_cast_fits (chain : Nat) (hc : chain < 2^32) : chain % 2^64 = chain :=
  cast_exact _ _ (by omega)

def encodeS0 (r c t p d : Nat) : State :=
  put (put (put (put (fieldInput [r,c,t,p,d]) 2 (.word r)) 6 (.word c)) 5 (.word c)) 7 (.pair (c*2^32) false)
def encodeS1 (r c t p d : Nat) : State :=
  put (put (put (put (encodeS0 r c t p d) 4 (.word (c*2^32))) 9 (.word p)) 8 (.word p)) 10 (.pair (packed c p) false)

theorem encode_block0 (r c t p d : Nat) (hc : c < 2^32) :
    advance encodeGraph 0 (fieldInput [r,c,t,p,d]) = some (.next 1 (encodeS0 r c t p d)) := by
  let s := fieldInput [r,c,t,p,d]
  let s' := put (put s 2 (.word r)) 6 (.word c)
  let s'' := put s' 5 (.word c)
  let preCode : List Instr := [.storageLive 2,.field 2 1 0,.storageLive 3,.storageLive 4,.storageLive 5,.storageLive 6,.field 6 1 1]
  let postCode : List Instr := [.cast 5 (.reg 6) 64,.storageDead 6,.overflow 7 .mul 64 (.reg 5) (.lit (2^32))]
  have hprefix : steps preCode s = some s' := rfl
  have hcast : step s' (.cast 5 (.reg 6) 64) = some s'' := cast_known s' 5 64 c (.reg 6) rfl (by omega)
  have hmul : step s'' (.overflow 7 .mul 64 (.reg 5) (.lit (2^32))) = some (encodeS0 r c t p d) :=
    overflow_mul_known s'' 7 64 c (2^32) (.reg 5) (.lit (2^32)) rfl rfl (chain_product_fits c hc)
  have hsteps : steps (preCode ++ postCode) s = some (encodeS0 r c t p d) := by
    rw [steps_append,hprefix]
    change steps postCode s' = _
    change (step s' (.cast 5 (.reg 6) 64)).bind (steps [.storageDead 6,.overflow 7 .mul 64 (.reg 5) (.lit (2^32))]) = _
    rw [hcast]
    change (step s'' (.overflow 7 .mul 64 (.reg 5) (.lit (2^32)))).bind (steps []) = _
    rw [hmul]
    rfl
  exact advance_assert_ok encodeGraph 0 7 1 (c*2^32) s (encodeS0 r c t p d) (preCode++postCode) rfl hsteps rfl

theorem encode_block1 (r c t p d : Nat) (hc : c < 2^32) (hp : p < 2^32) :
    advance encodeGraph 1 (encodeS0 r c t p d) = some (.next 2 (encodeS1 r c t p d)) := by
  let s := encodeS0 r c t p d
  let s' := put (put s 4 (.word (c*2^32))) 9 (.word p)
  let s'' := put s' 8 (.word p)
  let preCode : List Instr := [.pairWord 4 7,.storageDead 5,.storageLive 8,.storageLive 9,.field 9 1 3]
  let postCode : List Instr := [.cast 8 (.reg 9) 64,.storageDead 9,.overflow 10 .add 64 (.reg 4) (.reg 8)]
  have hprefix : steps preCode s = some s' := rfl
  have hcast : step s' (.cast 8 (.reg 9) 64) = some s'' := cast_known s' 8 64 p (.reg 9) rfl (by omega)
  have hadd : step s'' (.overflow 10 .add 64 (.reg 4) (.reg 8)) = some (encodeS1 r c t p d) :=
    overflow_add_known s'' 10 64 (c*2^32) p (.reg 4) (.reg 8) rfl rfl (packed_fits c p hc hp)
  have hsteps : steps (preCode ++ postCode) s = some (encodeS1 r c t p d) := by
    rw [steps_append,hprefix]
    change steps postCode s' = _
    change (step s' (.cast 8 (.reg 9) 64)).bind (steps [.storageDead 9,.overflow 10 .add 64 (.reg 4) (.reg 8)]) = _
    rw [hcast]
    change (step s'' (.overflow 10 .add 64 (.reg 4) (.reg 8))).bind (steps []) = _
    rw [hadd]
    rfl
  exact advance_assert_ok encodeGraph 1 10 2 (packed c p) s (encodeS1 r c t p d) (preCode++postCode) rfl hsteps rfl

theorem encode_block2 (r c t p d : Nat) :
    advance encodeGraph 2 (encodeS1 r c t p d) = some (.done (.encoded [r,packed c p,t,d])) := rfl

theorem encode_graph_exec (r c t p d : Nat) (hc : c < 2^32) (hp : p < 2^32) :
    run encodeGraph (fieldInput [r,c,t,p,d]) = some (.encoded [r,packed c p,t,d]) := by
  unfold run
  rw [execute_next encodeGraph 11 0 1 _ _ (encode_block0 r c t p d hc)]
  rw [execute_next encodeGraph 10 1 2 _ _ (encode_block1 r c t p d hc hp)]
  exact execute_done encodeGraph 9 2 _ _ (encode_block2 r c t p d)

theorem decoded_chain_fits (x : Nat) (hx : x < 2^64) : x / 2^32 < 2^32 := by omega

theorem decoded_purpose_fits (x : Nat) : x % 2^32 < 2^32 := Nat.mod_lt _ (by decide)

theorem quotient_word_fits (x : Nat) (hx : x < 2^64) : x / 2^32 < 2^64 :=
  Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx

theorem decode_block0 (r x t d : Nat) (hx : x < 2^64) :
    advance decodeGraph 0 (fieldInput [r,x,t,d]) = some (.done (.address [r,x/2^32,t,x%2^32,d])) := by
  let s := fieldInput [r,x,t,d]
  let s1 := put (put s 2 (.word r)) 5 (.word x)
  let s2 := put s1 4 (.word (x/2^32))
  let s3 := put s2 3 (.word (x/2^32))
  let s4 := put s3 6 (.word t)
  let s5 := put s4 8 (.word (x%2^32))
  let s6 := put s5 7 (.word (x%2^32))
  let result := Result.address [r,x/2^32,t,x%2^32,d]
  let s7 := put (put s6 9 (.word d)) 0 (.result result)
  let preCode : List Instr := [.storageLive 2,.field 2 1 0,.storageLive 3,.storageLive 4,.field 5 1 1]
  let midCode : List Instr := [.storageDead 4,.storageLive 6,.field 6 1 2,.storageLive 7,.storageLive 8]
  let postCode : List Instr := [.storageDead 8,.storageLive 9,.field 9 1 3,.resultFields true [2,3,6,7,9],.storageDead 9,.storageDead 7,.storageDead 6,.storageDead 3,.storageDead 2]
  let divI := Instr.arithmetic 4 .div 64 (.reg 5) (.lit (2^32))
  let castQ := Instr.cast 3 (.reg 4) 32
  let remI := Instr.arithmetic 8 .rem 64 (.reg 5) (.lit (2^32))
  let castR := Instr.cast 7 (.reg 8) 32
  have hpre : steps preCode s = some s1 := rfl
  have hdiv : step s1 divI = some s2 := arithmetic_div_known s1 4 64 x (2^32) (.reg 5) (.lit (2^32)) rfl rfl (by decide) (quotient_word_fits x hx)
  have hcastQ : step s2 castQ = some s3 := cast_known s2 3 32 (x/2^32) (.reg 4) rfl (decoded_chain_fits x hx)
  have hmid : steps midCode s3 = some s4 := rfl
  have hrem : step s4 remI = some s5 := arithmetic_rem_known s4 8 64 x (2^32) (.reg 5) (.lit (2^32)) rfl rfl (by decide) (by have := decoded_purpose_fits x; omega)
  have hcastR : step s5 castR = some s6 := cast_known s5 7 32 (x%2^32) (.reg 8) rfl (decoded_purpose_fits x)
  have hpost : steps postCode s6 = some s7 := rfl
  let code := preCode ++ (divI::castQ::(midCode ++ (remI::castR::postCode)))
  have hsteps : steps code s = some s7 := by
    change steps (preCode ++ _) s = _
    rw [steps_append,hpre]
    change (step s1 divI).bind (steps (castQ::(midCode ++ (remI::castR::postCode)))) = _
    rw [hdiv]
    change (step s2 castQ).bind (steps (midCode ++ (remI::castR::postCode))) = _
    rw [hcastQ]
    change steps (midCode ++ (remI::castR::postCode)) s3 = _
    rw [steps_append,hmid]
    change (step s4 remI).bind (steps (castR::postCode)) = _
    rw [hrem]
    change (step s5 castR).bind (steps postCode) = _
    rw [hcastR]
    exact hpost
  exact advance_return_ok decodeGraph 0 s s7 code result rfl hsteps rfl

theorem decode_graph_exec (r x t d : Nat) (hx : x < 2^64) :
    run decodeGraph (fieldInput [r,x,t,d]) = some (.address [r,x/2^32,t,x%2^32,d]) := by
  exact execute_done decodeGraph 11 0 _ _ (decode_block0 r x t d hx)

theorem unpack_chain (c p : Nat) (hp : p < 2^32) : packed c p / 2^32 = c := by
  unfold packed
  omega

theorem unpack_purpose (c p : Nat) (hp : p < 2^32) : packed c p % 2^32 = p := by
  unfold packed
  omega

theorem repack_words (x : Nat) : packed (x/2^32) (x%2^32) = x := by
  unfold packed
  omega

theorem rank_reference_rank_iff (b w n : Nat) : rankReference b w = .rank n ↔
    0 < b ∧ b ≤ 2^64 ∧ w < 2^64/b*b ∧ n = w%b := by
  by_cases hz : b = 0
  · simp [rankReference,hz]
  · have hb0 : 0 < b := Nat.pos_of_ne_zero hz
    by_cases hb : 2^64 < b
    · simp [rankReference,hb,Nat.not_le.mpr hb]
    · have hbl : b ≤ 2^64 := Nat.le_of_not_gt hb
      by_cases hr : 2^64/b*b ≤ w
      · simp [rankReference,hz,hb,hr,Nat.not_lt.mpr hr]
      · have hrl : w < 2^64/b*b := Nat.lt_of_not_ge hr
        simp [rankReference,hz,hb,hr,hb0,hbl,hrl,eq_comm]

theorem rank_reference_range (b w n : Nat) (h : rankReference b w = .rank n) : n < b := by
  obtain ⟨hb,_,_,hn⟩ := (rank_reference_rank_iff b w n).mp h
  rw [hn]
  exact Nat.mod_lt _ hb

theorem rank_reference_word_range (b w n : Nat) (hw : w < 2^64) (h : rankReference b w = .rank n) : n < 2^64 := by
  obtain ⟨_,_,_,hn⟩ := (rank_reference_rank_iff b w n).mp h
  rw [hn]
  exact remainder_fits_word w b 64 hw

theorem packed_injective (c p c' p' : Nat) (hp : p < 2^32) (hp' : p' < 2^32)
    (h : packed c p = packed c' p') : c = c' ∧ p = p' := by
  constructor
  · rw [← unpack_chain c p hp, h, unpack_chain c' p' hp']
  · rw [← unpack_purpose c p hp, h, unpack_purpose c' p' hp']

theorem decode_encoded_words (r c t p d : Nat) (hc : c < 2^32) (hp : p < 2^32) :
    run decodeGraph (fieldInput [r,packed c p,t,d]) = some (.address [r,c,t,p,d]) :=
  (decode_graph_exec r (packed c p) t d (packed_fits c p hc hp)).trans
    (by rw [unpack_chain c p hp,unpack_purpose c p hp])

theorem encode_decoded_fields (r x t d : Nat) (hx : x < 2^64) :
    run encodeGraph (fieldInput [r,x/2^32,t,x%2^32,d]) = some (.encoded [r,x,t,d]) :=
  (encode_graph_exec r (x/2^32) t (x%2^32) d (decoded_chain_fits x hx) (decoded_purpose_fits x)).trans
    (by rw [repack_words x])

theorem accepted_rank_refines (text : String) (p : Program) (b w : Nat) (hw : w < 2^64)
    (h : checked .rank text = some p) : runText .rank text (rankInput b w) = some (rankReference b w) :=
  (accepted_text_execution .rank text p (rankInput b w) h).trans (rank_graph_exec b w hw)

theorem accepted_encode_refines (text : String) (g : Program) (r c t p d : Nat)
    (hc : c < 2^32) (hp : p < 2^32) (h : checked .encode text = some g) :
    runText .encode text (fieldInput [r,c,t,p,d]) = some (.encoded [r,packed c p,t,d]) :=
  (accepted_text_execution .encode text g (fieldInput [r,c,t,p,d]) h).trans (encode_graph_exec r c t p d hc hp)

theorem accepted_decode_refines (text : String) (g : Program) (r x t d : Nat)
    (hx : x < 2^64) (h : checked .decode text = some g) :
    runText .decode text (fieldInput [r,x,t,d]) = some (.address [r,x/2^32,t,x%2^32,d]) :=
  (accepted_text_execution .decode text g (fieldInput [r,x,t,d]) h).trans (decode_graph_exec r x t d hx)

end AxiomInfer.L4Campaign.Round99
