import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
namespace XuGap.NativePairSafeMargin947
noncomputable section

/-- Choose the one fixed geometric margin after the actual point cap C,
before taking the terminal side large. -/
def safeMargin (C:ℝ):ℝ:=1/(224*(1+C^4))

theorem safeMargin_pos (C:ℝ):0<safeMargin C:=by
  unfold safeMargin
  positivity

theorem safeMargin_le_one (C:ℝ):safeMargin C≤1:=by
  unfold safeMargin
  apply (div_le_iff₀ (by positivity : 0<224*(1+C^4))).2
  nlinarith [sq_nonneg (C^2)]

theorem safeMargin_pays_loss (C:ℝ):112*C^4*safeMargin C≤1/2:=by
  unfold safeMargin
  rw [←mul_div_assoc,mul_one]
  apply (div_le_iff₀ (by positivity : 0<224*(1+C^4))).2
  nlinarith only

end
end XuGap.NativePairSafeMargin947
#print axioms XuGap.NativePairSafeMargin947.safeMargin_pos
#print axioms XuGap.NativePairSafeMargin947.safeMargin_le_one
#print axioms XuGap.NativePairSafeMargin947.safeMargin_pays_loss
