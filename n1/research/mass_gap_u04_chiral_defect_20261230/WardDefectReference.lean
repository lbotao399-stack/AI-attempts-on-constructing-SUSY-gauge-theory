import XuGap.WardDefectInterpolation

/-!
# The positive restricted reference
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram
namespace XuGap.WardDefect

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)
    (p q : ℕ) (b : ℝ)

def reference := retained A p q b ^ ((↑(4*p:ℕ):ℝ)⁻¹)

theorem reference_nn : 0 ≤ reference A p q b :=
  Real.rpow_nonneg (retained_nn _ _ _ _) _

theorem reference_pow (hp : 0 < p) :
    reference A p q b ^ (4*p) = retained A p q b :=
  Real.rpow_inv_natCast_pow (retained_nn _ _ _ _) (by positivity)

theorem reference_continuous {X : Type*} [TopologicalSpace X] {B : X → Matrix I I ℂ}
    (h : Continuous B) (hp : 0 < p) :
    Continuous (fun x => reference (B x) p q b) :=
  (retained_continuous p q b h hp).rpow_const (fun _ => Or.inr (by positivity))

theorem witness (hp : 0 < p) (u : Finset I) (hu : u.card ≤ q) :
    raised (singular A) u b ≤ reference A p q b ^ 2 := by
  apply le_of_pow_le_pow_left₀ (show 2*p ≠ 0 by positivity) (sq_nonneg _)
  rw [← pow_mul,show 2*(2*p) = 4*p by omega,reference_pow _ _ _ _ hp]
  exact single_term _ _ _ _ u hu

theorem all_terms :
    ∑ u : Finset I, monomial A p b u = ‖(smooth A p b).det‖ := by
  simpa only [one_mul,one_pow] using (expansion A p b 1).symm

theorem reference_full (hp : 0 < p) :
    reference A p q b ≤ pressure A p b := by
  apply le_of_pow_le_pow_left₀ (show 4*p ≠ 0 by positivity) (pressure_nonneg _ _ _)
  rw [reference_pow _ _ _ _ hp,pressure,Real.rpow_inv_natCast_pow (norm_nonneg _) (by positivity),
    ← all_terms]
  exact Finset.sum_le_sum (fun u _ => by
    by_cases h : u.card ≤ q
    · simp only [if_pos h,le_refl]
    · simpa only [if_neg h] using monomial_nn A p b u)

#print axioms XuGap.WardDefect.reference
#print axioms XuGap.WardDefect.reference_nn
#print axioms XuGap.WardDefect.reference_pow
#print axioms XuGap.WardDefect.reference_continuous
#print axioms XuGap.WardDefect.witness
#print axioms XuGap.WardDefect.all_terms
#print axioms XuGap.WardDefect.reference_full

end XuGap.WardDefect
