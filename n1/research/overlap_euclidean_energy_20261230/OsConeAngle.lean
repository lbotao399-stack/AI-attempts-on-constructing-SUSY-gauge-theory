import OsConeClaim

/-!
# The common angular margin depends only on the cone slope
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection


theorem cone_angle_bound {c t : ℝ} (p : 0 < c) (h : |t| ≤ 4 * (Real.arctan c / 8)) :
    0 < Real.cos t ∧ |Real.sin t| < c * Real.cos t := by
  have k := Real.arctan_lt_pi_div_two c
  have a : 0 < Real.arctan c := by simpa only [Real.arctan_zero] using Real.arctan_lt_arctan p
  have u := abs_lt.mp (show |t| < Real.arctan c from by linarith)
  have ct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [u.1],u.2.trans k⟩
  have e : |Real.tan t| < c := by
    apply abs_lt.mpr
    constructor
    · have y := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith : -(Real.pi/2) < -Real.arctan c)
        (u.2.trans k) u.1
      rwa [Real.tan_neg,Real.tan_arctan] at y
    · have y := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
        (by linarith [u.1] : -(Real.pi/2) < t) k u.2
      rwa [Real.tan_arctan] at y
  rw [Real.tan_eq_sin_div_cos,abs_div,abs_of_pos ct] at e
  exact ⟨ct,(div_lt_iff₀ ct).mp e⟩

theorem angle : AngleClaim := by
  intro L R c p w k u _ e t h a m x f
  obtain ⟨ct,b⟩ := cone_angle_bound p h
  let y := x - time (x 0)
  have j : |⟪u,y⟫_ℝ| ≤ ‖y‖ := by simpa only [e,one_mul] using abs_real_inner_le_norm u y
  have z : |⟪u,y⟫_ℝ * Real.sin t| < x 0 * Real.cos t := by
    rw [abs_mul]
    calc
      _ ≤ ‖y‖ * (c * Real.cos t) := mul_le_mul j b.le (abs_nonneg _) (norm_nonneg _)
      _ = c * ‖y‖ * Real.cos t := by ring
      _ < _ := mul_lt_mul_of_pos_right (k a m x f) ct
  exact neg_lt_iff_pos_add'.mp (abs_lt.mp z).1

#print axioms OsReflection.cone_angle_bound
#print axioms OsReflection.angle
end OsReflection
