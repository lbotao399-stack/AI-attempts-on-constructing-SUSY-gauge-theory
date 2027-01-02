import Su2Fine.Chord
import Su2Construction.CenterSign

/-! Sharp closed-support face and shift bounds for the original gauge law, including all spin seams. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01 ActualU1WilsonGapAlgebraU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

open ActualU2APShiftPower ActualU1GaugeContinuityU01
variable [NeZero n] {β : ℝ} {U : Config n}

theorem as_background (h : U ∈ closure {V | gaugeDensity β V ≠ 0}) :
    U ∈ closure {V | backgroundWeight β 0 V ≠ 0} := by
  simpa only [zero_weight] using h

theorem face_chord (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (x : Site n) (μ ν : Fin 4) (hμν : μ < ν) :
    ‖adMatrix (plaquetteGroup U x μ ν)-1‖ ≤ (1/60:ℝ) := by
  have hc := closed_chord 0 β U (as_background h) x μ ν hμν
  have ht := sharp_chord (plaquetteGroup U x μ ν)
  rw [plaquette_group_matrix] at ht
  simp only [corrected,Pi.zero_apply,show centerElement 0 = 1 from rfl,
    fund_one,one_mul] at hc
  linarith

theorem face_compare (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (x : Site n) (μ ν : Fin 4) (hμν : μ < ν) :
    ‖adMatrix (U (x,μ)*U (advance x μ,ν)) -
      adMatrix (U (x,ν)*U (advance x ν,μ))‖ ≤ (1/60:ℝ) := by
  let A := U (x,μ)*U (advance x μ,ν)
  let B := U (x,ν)*U (advance x ν,μ)
  have hp : plaquetteGroup U x μ ν = A*B⁻¹ := by simp [plaquetteGroup,A,B,mul_assoc]
  have he : adMatrix A-adMatrix B=(adMatrix (plaquetteGroup U x μ ν)-1)*adMatrix B := by
    rw [hp,adjoint_mul A B⁻¹,adjoint_inverse,sub_mul,one_mul,mul_assoc,adjoint_unitaryL,mul_one]
  change ‖adMatrix A - adMatrix B‖ ≤ _
  rw [he]
  exact (norm_mul_le _ _).trans (by
    rw [ActualU1MatrixSpectralU01.unitary_norm _ (adjoint_unitaryL B),mul_one]
    exact face_chord h _ _ _ hμν)

theorem closed_switch (h : U ∈ closure {V | gaugeDensity β V ≠ 0})
    (μ ν : Fin 4) (hμν : μ < ν) : Switch (shift U μ) (shift U ν) (1/60) := by
  unfold Switch
  simp only [shift_block,blockShift_mul]
  rw [advancePerm_comm ν μ,blockShift_sub]
  apply blockShift_norm_le _ _ _ (by norm_num)
  intro x
  change ‖shiftFiber U μ x*shiftFiber U ν (advance x μ)-
    shiftFiber U ν x*shiftFiber U μ (advance x ν)‖≤_
  simp only [shiftFiber,seam_other x μ ν hμν.ne,seam_other x ν μ hμν.ne.symm,
    smul_mul_assoc,mul_smul_comm,smul_smul,fiberColor_mul,←adjoint_mul]
  rw [mul_comm (spinSeam x ν) (spinSeam x μ),←smul_sub,←fiberColor_sub,norm_smul,norm_mul]
  have hs (ι:Fin 4) : ‖spinSeam x ι‖=1 := by unfold spinSeam; split <;> simp
  rw [hs,hs,one_mul,one_mul]
  exact (fiberColor_norm_le _).trans (face_compare h x μ ν hμν)

end XuGap.Su2Construction.Fine
end
