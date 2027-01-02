import TargetLocalNoise.Sections

/-! The multiplier is one unnormalized density envelope. Two scalar integrals of this envelope will suffice. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {U : Set E} {F : Ω → E → Y} {b : Ω → ℝ}
theorem scale_loss {a t : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (ht : 0 ≤ t) :
    loss (a*t) ≤ a * loss t := by
  unfold loss
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (add_le_add_right (mul_le_of_le_one_left ht ha') 1) 5) (by positivity)

def charge (M r s a : ℝ) (B K : Ω → ℝ) (w : Ω) :=
  (729 * (720 * M * r^3 + 2 * M * s^2)) * B w +
    (729 * 4326 * M * a) * (B w * loss (K w))

omit [MeasurableSpace Ω] in
theorem cap {M r s a : ℝ} {B K : Ω → ℝ} {w : Ω}
    (hm : 0 ≤ M) (hr : 0 ≤ r) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hb : 0 ≤ B w) (ht : 0 ≤ K w) {k : ℕ} (hk : k ≤ 6) :
    3^k * (B w * budget M r s (a*K w)) ≤ charge M r s a B K w := by
  have hp := positive_budget (s:=s) hm hr (mul_nonneg ha ht)
  have h3 : (3:ℝ)^k ≤ 729 := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk).trans_eq (by norm_num)
  refine (mul_le_mul_of_nonneg_right h3 (mul_nonneg hb hp)).trans ?_
  unfold budget charge
  linarith [mul_le_mul_of_nonneg_left (scale_loss ha ha' ht)
    (show 0 ≤ M*B w by positivity)]

theorem payable (M r s a : ℝ) {B K : Ω → ℝ}
    (hb : Integrable B μ) (ht : Integrable (fun w => B w * loss (K w)) μ) :
    Integrable (charge M r s a B K) μ :=
  (hb.const_mul _).add (ht.const_mul _)

theorem price (M r s a : ℝ) {B K : Ω → ℝ}
    (hb : Integrable B μ) (ht : Integrable (fun w => B w * loss (K w)) μ) :
    (∫ w, charge M r s a B K w ∂μ) =
      729 * (720 * M * r^3 + 2 * M * s^2) * (∫ w, B w ∂μ) +
        729 * 4326 * M * a * (∫ w, B w * loss (K w) ∂μ) := by
  unfold charge
  rw [integral_add (hb.const_mul _) (ht.const_mul _),integral_const_mul,integral_const_mul]

end
end TargetLocalNoise

#print axioms TargetLocalNoise.scale_loss
#print axioms TargetLocalNoise.charge
#print axioms TargetLocalNoise.cap
#print axioms TargetLocalNoise.payable
#print axioms TargetLocalNoise.price
