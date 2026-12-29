import XuGap.ActualCommonRNSpectralCompactLp
noncomputable section
open Set MeasureTheory Topology
open scoped CompactlySupported
namespace XuGap
variable (μ:Measure FourMomentum) [μ.Regular]
theorem actualCompactToLp_add (f g:C_c(FourMomentum,ℂ)):
    actualCompactToLp μ (f+g)=actualCompactToLp μ f+actualCompactToLp μ g:=
  MemLp.toLp_add (actualCompactMemLp μ f) (actualCompactMemLp μ g)
theorem actualCompactToLp_smul (a:ℂ) (f:C_c(FourMomentum,ℂ)):
    actualCompactToLp μ (a•f)=a•actualCompactToLp μ f:=
  MemLp.toLp_const_smul a (actualCompactMemLp μ f)
theorem actualCompactToLp_zero:actualCompactToLp μ 0=0:=by
  rw [←zero_smul ℂ (0:C_c(FourMomentum,ℂ))] at *
  rw [actualCompactToLp_smul,zero_smul]
#print axioms XuGap.actualCompactToLp_add
#print axioms XuGap.actualCompactToLp_smul
end XuGap
