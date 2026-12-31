import PhysicalWindows.Lower

/-! An explicit positive scale works simultaneously for every period and every admitted selection at the fixed stencil sizes. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

variable {B Kf Kc Kt R : ℕ} {D t : ℝ}

def coefficient (B Kf Kc Kt R : ℕ) (D : ℝ) :=
  cost B Kf Kc Kt * (2*(multiplicity R:ℝ)*D^2)*(multiplicity R:ℝ)

def delay (B Kf Kc Kt R : ℕ) (D : ℝ) :=
  1/(1+2*coefficient B Kf Kc Kt R D)

theorem coefficient_nn : 0 ≤ coefficient B Kf Kc Kt R D := by
  have h : 0 ≤ cost B Kf Kc Kt := cost_nn
  unfold coefficient
  positivity

theorem delay_range : 0 < delay B Kf Kc Kt R D ∧ delay B Kf Kc Kt R D ≤ 1 := by
  have h : 0 ≤ coefficient B Kf Kc Kt R D := coefficient_nn
  unfold delay
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩

theorem absorb (h : 0 ≤ t) (ht : t ≤ delay B Kf Kc Kt R D) : absorbed B Kf Kc Kt R D t := by
  have b : 0 ≤ coefficient B Kf Kc Kt R D := coefficient_nn
  have k := mul_le_of_le_one_right h (ht.trans delay_range.2)
  rw [delay,le_div_iff₀ (by positivity)] at ht
  have e : coefficient B Kf Kc Kt R D * (t*t) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left k b).trans (by linarith)
  unfold coefficient at e
  unfold absorbed
  convert e using 1
  ring

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.coefficient
#print axioms XuGap.PhysicalWindows.delay
#print axioms XuGap.PhysicalWindows.coefficient_nn
#print axioms XuGap.PhysicalWindows.delay_range
#print axioms XuGap.PhysicalWindows.absorb
