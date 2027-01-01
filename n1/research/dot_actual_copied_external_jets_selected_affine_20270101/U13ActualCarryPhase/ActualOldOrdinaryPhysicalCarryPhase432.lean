import ActualOldOrdinaryAliasFineCrossingPhase432
import OriginalActualPhysicalFlatCellCore851
/-! Exact minus Fourier phase under the actual signed integer lift
shift d−single μ w. This identity is independent of integration. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryPhysicalCarryDot432(p:Momentum)(d:LiftVector)(μ:Fin 4)(w:ℤ):
    dotLift p (d-Pi.single μ w)=dotLift p d-p μ*(w:ℝ):=by
  unfold dotLift
  simp only [Pi.sub_apply,Int.cast_sub,mul_sub,Finset.sum_sub_distrib]
  congr 1
  simp [Pi.single_apply]

theorem actualOldOrdinaryPhysicalCarryPhase432(p:Momentum)(d:LiftVector)(μ:Fin 4)(w:ℤ):
    Complex.exp (-Complex.I*(dotLift p (d-Pi.single μ w):ℂ))=
      Complex.exp (-Complex.I*(dotLift p d:ℂ))*Complex.exp (Complex.I*(p μ:ℂ)*(w:ℂ)):=by
  rw [actualOldOrdinaryPhysicalCarryDot432 p d μ w]
  push_cast
  rw [show -Complex.I*((dotLift p d:ℂ)-(p μ:ℂ)*(w:ℂ))=
    -Complex.I*(dotLift p d:ℂ)+Complex.I*(p μ:ℂ)*(w:ℂ) by ring,Complex.exp_add]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPhysicalCarryDot432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryPhysicalCarryPhase432
