import SeaEndpoint.Weight

/-! The real adjoint entry is a bounded continuous function of the original SU(2) matrix. Its three squared coordinates add to one. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaEndpoint

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaWidths SeaFloor
variable (a b : Fin 3)

def channel (u : SU2) : ℝ := adjColor u a b

theorem channel_cont : Continuous (channel a b) :=
  ActualU1SourceWellDefinedU01.adjColor_continuous _ _

theorem channel_sum (u : SU2) : ∑ k : Fin 3, channel a k u ^ 2 = 1 := by
  have e := SeaGeometry.rotated_length u a
  simpa only [adMatrix,Complex.norm_real,Real.norm_eq_abs,sq_abs,channel] using e

theorem channel_bound (u : SU2) : |channel a b u| ≤ 1 := by
  have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun i => channel a i u ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ b)
  rw [channel_sum] at h
  exact le_of_sq_le_sq (by simpa [sq_abs] using h) (by norm_num)

theorem right_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : SU2) (F : SU2 → E) :
    (∫ u, F (u*g) ∂gaugeHaar) = ∫ u, F u ∂gaugeHaar := by
  let e : SU2 ≃ᵐ SU2 := {
    toFun := (· * g)
    invFun := (· * g⁻¹)
    left_inv := fun _ => mul_inv_cancel_right _ _
    right_inv := fun _ => inv_mul_cancel_right _ _
    measurable_toFun := (continuous_id.mul continuous_const).measurable
    measurable_invFun := (continuous_id.mul continuous_const).measurable }
  exact (right_haar g).integral_comp e.measurableEmbedding F

#print axioms XuGap.SeaEndpoint.channel
#print axioms XuGap.SeaEndpoint.channel_cont
#print axioms XuGap.SeaEndpoint.channel_sum
#print axioms XuGap.SeaEndpoint.channel_bound
#print axioms XuGap.SeaEndpoint.right_law

end XuGap.SeaEndpoint
