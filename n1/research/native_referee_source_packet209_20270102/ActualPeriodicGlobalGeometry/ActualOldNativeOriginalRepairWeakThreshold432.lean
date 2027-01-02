import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace XuGap.ActualRepairRectCuts432
noncomputable section

/-- A fixed actual raw weak-face threshold for the original repair
selector A=1/C0 and bounded physical owner box. It is chosen before
all periods, raw fields and sampled Haar frames. -/
def actualOriginalRepairWeakThreshold432(C0 H:ℕ):ℝ:=
  (1:ℝ)/(12*(C0:ℝ)*(4*(H:ℝ)+1))

theorem actualOriginalRepairWeakThresholdPrice432(C0 H:ℕ)(hC:0<C0):
    0<actualOriginalRepairWeakThreshold432 C0 H ∧
      6*actualOriginalRepairWeakThreshold432 C0 H*(4*(H:ℝ)+1)≤1/(C0:ℝ):=by
  have hc:0<(C0:ℝ):=by exact_mod_cast hC
  have hH:0<4*(H:ℝ)+1:=by positivity
  unfold actualOriginalRepairWeakThreshold432
  constructor
  · positivity
  · have h1:6*(1/(12*(C0:ℝ)*(4*(H:ℝ)+1)))*(4*(H:ℝ)+1)=1/(2*(C0:ℝ)):=by
      field_simp
      <;> ring
    rw [h1]
    apply one_div_le_one_div_of_le hc
    linarith

#print axioms actualOriginalRepairWeakThresholdPrice432
end
end XuGap.ActualRepairRectCuts432
