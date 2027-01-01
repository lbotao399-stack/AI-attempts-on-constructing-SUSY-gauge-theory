import TargetGradedClusters.Anchor

/-! Use the actual diameter as polynomial weight. One integer power strictly above dimension plus moment order suffices. -/

namespace TargetGradedClusters
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open Step16Joint
open Finset TargetEnclosingTest
variable {n : ℕ} {V : Type*}
def scaleAt (o : GoT.E4) (z : Index n) := 1 + diam (arrangement o z)

theorem majorant {B : ℝ} (o : GoT.E4) {k M : ℕ} (u : 4*n + k < M)
    (z : Index n) {f : ℝ} (h : 0 ≤ f) (e : scaleAt o z ^ M * f ≤ B) :
    scaleAt o z ^ k * f ≤ B * summand (4*n) z := by
  have q : 1 ≤ scaleAt o z := le_add_of_nonneg_right (diam_nonneg _)
  have w : (radius z:ℝ)+1 ≤ scaleAt o z := by
    rw [add_comm]
    exact add_le_add_right (lower _ _) _
  rw [summand,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (scaleAt o z^k * f) * scaleAt o z^(4*n+1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) w _)
        (mul_nonneg (pow_nonneg (zero_le_one.trans q) _) h)
    _ ≤ _ := by
      rw [mul_right_comm,← pow_add]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ q (by omega : k+(4*n+1) ≤ M)) h).trans e

theorem moments (o : GoT.E4) {k M : ℕ} (u : 4*n + k < M)
    {B : ℝ} (b : 0 ≤ B) (f : Index n → ℂ)
    (h : ∀ z, scaleAt o z ^ M * ‖f z‖ ≤ B) :
    Summable (fun z => scaleAt o z ^ k * ‖f z‖) ∧
    ∑' z, scaleAt o z ^ k * ‖f z‖ ≤ B * ((4:ℝ)^(4*n) * 2) := by
  have e := (relative (4*n)).1.mul_left B
  have q (z) : 0 ≤ scaleAt o z ^ k * ‖f z‖ :=
    mul_nonneg (pow_nonneg (add_nonneg zero_le_one (diam_nonneg _)) _) (norm_nonneg _)
  have l (z) := majorant o u z (norm_nonneg _) (h z)
  have v := Summable.of_nonneg_of_le q l e
  refine ⟨v,(v.tsum_le_tsum l e).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left (relative (4*n)).2 b

end
end TargetGradedClusters

#print axioms TargetGradedClusters.scaleAt
#print axioms TargetGradedClusters.majorant
#print axioms TargetGradedClusters.moments
