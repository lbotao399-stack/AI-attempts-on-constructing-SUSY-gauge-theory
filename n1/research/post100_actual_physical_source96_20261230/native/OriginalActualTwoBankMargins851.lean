import Mathlib

/-! Original two-bank preselection constants from packet80. Exact rational
margins, no floating-point inference or new source approximation. -/
namespace XuGap.ActualTwoBankMargins851
noncomputable section
def theta : ℝ := 745/1000
def qbar : ℝ := 1338/1000
def certifiedAction : ℝ := (998/1000)*(9*Real.pi^2/5)
theorem variance_margin : theta*qbar=99681/100000 ∧ theta*qbar<1 := by
  norm_num [theta,qbar]
theorem reserve_subdivision : theta*qbar+1/1000+1/1000<1 := by
  norm_num [theta,qbar]
/-- Physical action multiplier slope β/s=3/π² and two-bank λ=θβ/2.
The true low charge certificate is at least the prescribed action. -/
theorem two_bank_action_margin : 2<theta/2*(3/Real.pi^2)*certifiedAction:=by
  unfold theta certifiedAction
  have hp : Real.pi^2 ≠ 0 := by positivity
  field_simp
  nlinarith [sq_pos_of_pos Real.pi_pos]
end
end XuGap.ActualTwoBankMargins851
#print axioms XuGap.ActualTwoBankMargins851.variance_margin
#print axioms XuGap.ActualTwoBankMargins851.reserve_subdivision
#print axioms XuGap.ActualTwoBankMargins851.two_bank_action_margin
