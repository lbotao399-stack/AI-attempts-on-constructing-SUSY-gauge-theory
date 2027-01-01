import ActualOldFrameObjectiveGauge432
import ActualOldAdjColorInverseVectorCore432
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Original undressed protected frame log rotation is an
invertible real finite linear map on SAME completed coordinate
space; inverse uses true SU2 inverse, no arbitrary basis fit. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped Matrix BigOperators
noncomputable section
variable {I:Type}[Fintype I]

def actualOldFrameLogGaugeLinear432(u:SU2):FrameVec I→ₗ[ℝ]FrameVec I where
  toFun:=actualOldFrameLogGauge432 u
  map_add' a b:=by
    funext p
    simp [actualOldFrameLogGauge432,actualOldRootColorRotate432,Pi.add_apply,mul_add,Finset.sum_add_distrib]
  map_smul' t a:=by
    funext p
    simp only [actualOldFrameLogGauge432,actualOldRootColorRotate432,Pi.smul_apply,
      RingHom.id_apply,smul_eq_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

def actualOldFrameLogGaugeCLM432(u:SU2):FrameVec I→L[ℝ]FrameVec I:=
  ⟨actualOldFrameLogGaugeLinear432 u,LinearMap.continuous_of_finiteDimensional _⟩

theorem actualOldFrameLogGaugeInverse432(u:SU2)(z:FrameVec I):
    actualOldFrameLogGauge432 u (actualOldFrameLogGauge432 u⁻¹ z)=z:=by
  funext p
  exact Step17Source.Occupied.Marked.actualOldAdjColorInverseVector432 u (fun c=>z (p.1,c)) p.2

theorem actualOldFrameLogGaugeMatrixNorm432(u:SU2)(z:FrameVec I):
    ∑p:FrameSlot I,(actualOldFrameLogGauge432 u z p)^2=∑p:FrameSlot I,(z p)^2:=by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  exact Step17Source.Occupied.Marked.actualOldAdjColorNorm432 u (fun c=>z (p,c))

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameLogGaugeInverse432
#print axioms Step17Source.Occupied.HardTwo.actualOldFrameLogGaugeMatrixNorm432
