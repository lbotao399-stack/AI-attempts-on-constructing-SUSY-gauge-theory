import ScalarCentering.Selector

/-! A signed root probe using the first generation of descendants. -/
namespace ScalarCentering

variable (X : Box) (t : ℕ)

instance : NeZero X.L := ⟨by linarith [X.large]⟩

noncomputable def childDifference (g : Point → ℝ) :=
  g 0 - mean (fun r : Grid X.L => g (site (X.a (t+1)) r))

noncomputable def probe (g : Point → ℝ) :=
  (X.a t)⁻¹ * resolution X.L t * childDifference X t g

theorem child_mesh : X.a t = X.L * X.a (t+1) := by
  simpa [Box.m] using mesh_ratio X (Nat.le_succ t)

theorem child_count : X.n (t+1) = X.n t * X.L := by
  simp only [Box.n, pow_succ, mul_assoc]

theorem child_distance (r : Grid X.L) : ‖site (X.a (t+1)) r‖ ≤ X.a t := by
  have ha := (spacing X t).1
  have hb := (spacing X (t+1)).1
  apply (pi_norm_le_iff_of_nonneg ha.le).mpr
  intro i
  rw [site, Real.norm_eq_abs, abs_of_nonneg (by positivity), child_mesh X t]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (r i).isLt.le) hb.le

/-- Only the Lipschitz part of the unit norm is needed. -/
theorem probe_norm {g : Point → ℝ}
    (hl : ∀ x y, resolution X.L t * ‖g y - g x‖ ≤ ‖y - x‖) :
    ‖probe X t g‖ ≤ 1 := by
  let D (r : Grid X.L) := g 0 - g (site (X.a (t+1)) r)
  have he : childDifference X t g = mean D := by
    unfold childDifference D
    rw [mean_sub (fun _ => g 0) (fun r : Grid X.L => g (site (X.a (t+1)) r)), mean_const]
  have ha := (spacing X t).1
  have hr : 0 < resolution X.L t := pace_pos (ratio_pos X) _ _
  have hd (r : Grid X.L) : ‖D r‖ ≤ X.a t / resolution X.L t := by
    rw [le_div_iff₀ hr, mul_comm]
    exact (hl _ _).trans (by rw [zero_sub, norm_neg]; exact child_distance X t r)
  rw [probe, he, norm_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (mean_bound hd) (by positivity))
  field_simp

theorem probe_constant (v : ℝ) : probe X t (fun _ => v) = 0 := by
  simp [probe, childDifference, mean_const]

theorem child_identity (f : Point → ℝ) :
    childDifference X t (gridSum (X.n t) (X.a t) f) =
      sample X t f - sample X (t+1) f := by
  unfold childDifference
  rw [exact_center (child_mesh X t), ← child_count, ← sample_total]
  rfl

end ScalarCentering

#print axioms ScalarCentering.child_mesh
#print axioms ScalarCentering.child_count
#print axioms ScalarCentering.child_distance
#print axioms ScalarCentering.probe_norm
#print axioms ScalarCentering.probe_constant
#print axioms ScalarCentering.child_identity
