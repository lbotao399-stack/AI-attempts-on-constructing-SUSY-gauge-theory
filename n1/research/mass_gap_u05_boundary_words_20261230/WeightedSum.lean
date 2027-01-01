import BoundaryWords.FreeExpansion

/-! Positive coefficient weights define a seminorm on the free algebra. Cancellations can only decrease the estimate. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open TwistedVacuum PairedWords ThermalWords
variable {n k r : ℕ} {P Q : Obs n} {m : ℝ}

theorem weighted_sum_over (m : ℝ) (P : Obs n) {s : Finset (FreeMonoid (Slot n))}
    (g : (coeffs P).support ⊆ s) :
    weighted m P = ∑ l ∈ s, ‖coeffs P l‖ * ((Real.sqrt m)⁻¹)^l.toList.length :=
  Finsupp.sum_of_support_subset _ g (fun l z => ‖z‖ * ((Real.sqrt m)⁻¹)^l.toList.length)
    (by simp)

theorem weighted_zero (n : ℕ) (m : ℝ) : weighted m (0 : Obs n) = 0 := by
  simp [weighted,coeffs_zero]

theorem weighted_add (m : ℝ) (P Q : Obs n) :
    weighted m (P+Q) ≤ weighted m P + weighted m Q := by
  classical
  let s := (coeffs P).support ∪ (coeffs Q).support
  have v : (coeffs (P+Q)).support ⊆ s := by
    rw [coeffs_add]
    exact Finsupp.support_add
  rw [weighted_sum_over m _ v,weighted_sum_over m P Finset.subset_union_left,
    weighted_sum_over m Q Finset.subset_union_right,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [coeffs_add,Finsupp.add_apply,← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity)

theorem weighted_scale (m : ℝ) (c : ℂ) (P : Obs n) :
    weighted m (c • P) = ‖c‖ * weighted m P := by
  have v : (coeffs (c • P)).support ⊆ (coeffs P).support := by
    rw [coeffs_scale]
    exact Finsupp.support_smul
  rw [weighted_sum_over m _ v,weighted,Finset.mul_sum]
  simp only [coeffs_scale,Finsupp.smul_apply,smul_eq_mul,norm_mul,mul_assoc]

theorem weighted_sum {I : Type} (m : ℝ) (s : Finset I) (f : I → Obs n) :
    weighted m (∑ j ∈ s, f j) ≤ ∑ j ∈ s, weighted m (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [weighted_zero]
  | @insert i t ht ih =>
    rw [Finset.sum_insert ht,Finset.sum_insert ht]
    exact (weighted_add _ _ _).trans (add_le_add le_rfl ih)

theorem weighted_sub (m : ℝ) (P Q : Obs n) :
    weighted m (P-Q) ≤ weighted m P + weighted m Q := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul,sub_eq_add_neg] using
    weighted_add m P ((-1:ℂ) • Q) |>.trans
      (le_of_eq (congrArg (weighted m P + ·) (weighted_scale m (-1:ℂ) Q)))

#print axioms BoundaryWords.weighted_sum_over
#print axioms BoundaryWords.weighted_zero
#print axioms BoundaryWords.weighted_add
#print axioms BoundaryWords.weighted_scale
#print axioms BoundaryWords.weighted_sum
#print axioms BoundaryWords.weighted_sub

end BoundaryWords
end
