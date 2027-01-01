import YM.Extra.WILSON_STARTUP.Ink
import YM.CF.Reef.Pole
import ActualPaperPureChargeGauge432
import ActualOldWilsonStartupSmallness432
namespace Paper
open YM YM.CF YM.CF.Reef YM.Lattice YM.Wilson YM.WilsonStartup YM.RG Filter
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 3000000
variable {n:Side}
/-- Literal algebra of Vale.ren/basicP, with original native energy and
residual. Heavy Vale.Bob alias is a separate definitional rebind. -/
def actualPaperStartupRen432(c:Clip)(U:Config SU.group n):ℝ :=
  energy U-∑p:Pressure.Cell n,Design.bulk c*WilsonStartup.residual SU.group p U
def actualPaperStartupBasicP432(c:Clip)(U:Config SU.group n):ℝ :=
  (actualPaperStartupRen432 c U+actualPaperStartupRen432 c (echo U))/2
theorem actualPaperStartupResidualEcho432(p:Pressure.Cell n)(U:Config SU.group n):
    WilsonStartup.residual SU.group p (echo U)=WilsonStartup.residual SU.group p U:=by
  unfold WilsonStartup.residual faceValue
  rw [Reef.echo_t]
  change surplus (YM.CF.Spire.polarT true (travel U p.1 (square p.2.val.1 p.2.val.2)))=surplus (travel U p.1 (square p.2.val.1 p.2.val.2))
  rw [actualPaperPolarTrueInner432,surplus_conjugate]
theorem actualPaperStartupEnergyEcho432(U:Config SU.group n):
    energy (echo U)=energy U:=by
  unfold energy faceValue
  simp_rw [Reef.echo_t,Reef.cold]
theorem actualPaperStartupBasicPRen432(c:Clip)(U:Config SU.group n):
    actualPaperStartupBasicP432 c U=actualPaperStartupRen432 c U:=by
  unfold actualPaperStartupBasicP432 actualPaperStartupRen432
  rw [actualPaperStartupEnergyEcho432]
  simp_rw [actualPaperStartupResidualEcho432]
  ring
theorem actualPaperStartupPureWilsonWeight432(c:Clip)(U:Config SU.group n)(β:ℝ):
    Real.exp (-β*actualPaperStartupBasicP432 c U) *
    Real.exp (∑p:Pressure.Cell n,-(β*Design.bulk c)*WilsonStartup.residual SU.group p U)=
      YM.Wilson.bare β U:=by
  rw [actualPaperStartupBasicPRen432,←Real.exp_add]
  unfold actualPaperStartupRen432 YM.Wilson.bare
  congr 1
  have hsum : (∑p:Pressure.Cell n,Design.bulk c*WilsonStartup.residual SU.group p U)=Design.bulk c*(∑p:Pressure.Cell n,WilsonStartup.residual SU.group p U):=by rw [Finset.mul_sum]
  have hsum2 : (∑p:Pressure.Cell n,-(β*Design.bulk c)*WilsonStartup.residual SU.group p U)=-(β*Design.bulk c)*(∑p:Pressure.Cell n,WilsonStartup.residual SU.group p U):=by rw [Finset.mul_sum]
  rw [hsum,hsum2]
  ring
/-- Native residual support-book budget is arbitrarily small relative to
the existing betaF-shifted Step10 smallness rate, all periods at once.
The fixed orient-derivative conversion constant can be included in K. -/
theorem actualPaperNativeStartupBookRate432 (k P:ℕ)(a K ε d:ℝ)
    (hK:0<K)(hε:0<ε):
    ∀ᶠ s:ℝ in atTop,∀b:BudgetPoint,
      b.order=k→b.power=P→b.supportExponent=a→
      b.threshold=Real.exp (-(s/2)+(Real.log s)^2)→
      K*Start.book SU.group b (2*Real.exp s)≤
        ε*((Real.sqrt (Real.exp s+d))⁻¹*(Real.sqrt (Real.exp s))⁻¹*Real.exp ((Real.log s)^2)):=by
  let C:ℝ:=K*(Fintype.card YM.Signed:ℝ)*(Fintype.card Lattice.PlaqAxes:ℝ)*
    Real.exp (a*5^4)*(2*Start.price SU.group k P)
  have hC:0<C:=by
    unfold C
    have hp:0<Start.price SU.group k P:=(Start.constants SU.group k P).1
    positivity
  filter_upwards [ActualOldWilsonStartupRate.rate_smallness C ε d hC hε] with s hs b hk hp ha ht
  have he:K*Start.book SU.group b (2*Real.exp s)=
      C*Real.exp s*(Real.exp (-(s/2)+(Real.log s)^2))^5:=by
    unfold Start.book Start.item Start.overhead C
    rw [hk,hp,ha,ht]
    ring
  rw [he]
  exact hs
end
end Paper
#print axioms Paper.actualPaperStartupResidualEcho432
#print axioms Paper.actualPaperStartupPureWilsonWeight432
#print axioms Paper.actualPaperNativeStartupBookRate432
