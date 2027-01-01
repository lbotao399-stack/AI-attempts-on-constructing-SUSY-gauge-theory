import TargetStressDecay.Scales

/-! Divide at physical energy t, including the endpoint t = E. No inverse at zero is used. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
def Split (B G : ℝ → ℝ) (A e : ℝ) : Prop :=
  ∀ E, 0 < E → E ≤ e → ∀ t : ℝ, 0 < t → t ≤ E →
    B E ≤ A * (E^3 * Real.sqrt E * t * Real.sqrt t + G E / t)

theorem split_low {B G : ℝ → ℝ} {A e : ℝ} (h : Split B G A e) : Low B G A e := by
  intro E p q y u
  have r : 0 < y := by linarith
  have v : E / y^2 ≤ E := div_le_self p.le (one_le_pow₀ u)
  unfold scaled
  apply (div_le_iff₀ (by positivity : 0 < E^5)).mpr
  apply (h E p q _ (by positivity) v).trans_eq
  rw [Real.sqrt_div p.le, Real.sqrt_sq r.le]
  have t := Real.sq_sqrt p.le
  calc
    _ = A * (E^4 * (Real.sqrt E)^2 / y^3 + y^2*G E/E) := by field_simp
    _ = _ := by rw [t]; field_simp

theorem split_of_bounds {B G F : ℝ → ℝ} {U : ℝ → ℝ → ℝ} {a b e : ℝ}
    (g : ∀ x, 0 < x → 0 ≤ G x)
    (l : ∀ E, 0 < E → E ≤ e → ∀ t, 0 < t → t ≤ E →
      U E t ≤ a * (E^3 * Real.sqrt E * t * Real.sqrt t))
    (m : ∀ E, 0 < E → E ≤ e → F E ≤ b * G E)
    (v : ∀ E, 0 < E → E ≤ e → ∀ t, 0 < t → t ≤ E → B E ≤ U E t + F E / t) :
    Split B G (max a b) e := by
  intro E p q t r s
  rw [mul_add]
  apply (v E p q t r s).trans
  apply add_le_add ((l E p q t r s).trans (mul_le_mul_of_nonneg_right
    (le_max_left a b) (by positivity)))
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((m E p q).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (g E p))) r.le

end
end TargetStressDecay

#print axioms TargetStressDecay.Split
#print axioms TargetStressDecay.split_low
#print axioms TargetStressDecay.split_of_bounds
