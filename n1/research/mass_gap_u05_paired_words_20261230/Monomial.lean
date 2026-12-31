import PairedWords.OpWord

/-! Uniform bounds for one signed term in the expansion of a fixed coefficient. No commutation of insertions is used. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {X I J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {M ε : ℝ} {d : ℕ}

def termValue (l : List J) (b : X →L[ℂ] ℂ) (A : J → Column X) (x : X) :=
  b (opWord A l x)

theorem operator_degree {A B : J → Column X} (hM : 1 ≤ M) (he : 0 ≤ ε)
    (h : ∀ j, Within M (M*ε) (A j) (B j)) {l : List J} (hd : l.length ≤ d) :
    Within (M^d) (d * M^d * ε) (opWord A l) (opWord B l) := by
  have hs := pow_le_pow_right₀ hM hd
  have hm : 0 ≤ M := by linarith
  exact (word_sensitivity h l).weaken hs (mul_le_mul_of_nonneg_right
    (mul_le_mul (Nat.cast_le.mpr hd) hs (by positivity) (Nat.cast_nonneg _)) he)

theorem term_sensitivity {A B : J → Column X} (hM : 1 ≤ M) (he : 0 ≤ ε)
    (h : ∀ j, Within M (M*ε) (A j) (B j)) {l : List J} (hd : l.length ≤ d)
    (b : X →L[ℂ] ℂ) {x : X} (hx : ‖x‖ ≤ M) :
    Within (‖b‖ * (M^d * M)) (‖b‖ * (d * M^d * M * ε))
      (termValue l b A x) (termValue l b B x) := by
  have hk := (operator_degree hM he h hd).apply (Within.same hx)
  have hh := (Within.same (le_refl ‖b‖)).apply hk
  rw [zero_mul,mul_zero,zero_add,add_zero,mul_right_comm _ ε M] at hh
  exact hh

#print axioms PairedWords.termValue
#print axioms PairedWords.operator_degree
#print axioms PairedWords.term_sensitivity

end PairedWords
end
