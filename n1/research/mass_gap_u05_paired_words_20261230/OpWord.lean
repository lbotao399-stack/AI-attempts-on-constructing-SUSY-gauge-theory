import PairedWords.Within

/-! A telescope in the actual multiplication order. Each slot, including repeated appearances of one marked array, is charged once. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {X I J : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
variable {M ε : ℝ} {d : ℕ}

abbrev Column (X : Type) [NormedAddCommGroup X] [NormedSpace ℂ X] := X →L[ℂ] X

def opWord (A : J → Column X) : List J → Column X
  | [] => ContinuousLinearMap.id ℂ X
  | a :: l => (A a).comp (opWord A l)

theorem word_sensitivity {A B : J → Column X} (h : ∀ j, Within M (M*ε) (A j) (B j))
    (l : List J) :
    Within (M^l.length) (l.length * M^l.length * ε) (opWord A l) (opWord B l) := by
  induction l with
  | nil =>
    simp only [opWord,List.length_nil,Nat.cast_zero,pow_zero,zero_mul]
    exact Within.same ContinuousLinearMap.norm_id_le
  | cons a l ih =>
    simp only [opWord,List.length_cons,Nat.cast_add,Nat.cast_one]
    have he := (h a).comp ih
    rw [pow_succ',show (l.length + 1 : ℝ) * (M * M^l.length) * ε =
      M*ε*M^l.length + M*(l.length*M^l.length*ε) by ring]
    exact he

theorem contractive_product {A B : J → Column X} (h : ∀ j, Within 1 ε (A j) (B j))
    (l : List J) :
    Within 1 (l.length * ε) (opWord A l) (opWord B l) := by
  simpa only [one_pow,mul_one] using word_sensitivity (M := 1) (ε := ε)
    (A := A) (B := B) (fun j => by simpa using h j) l

#print axioms PairedWords.Column
#print axioms PairedWords.opWord
#print axioms PairedWords.word_sensitivity
#print axioms PairedWords.contractive_product

end PairedWords
end
