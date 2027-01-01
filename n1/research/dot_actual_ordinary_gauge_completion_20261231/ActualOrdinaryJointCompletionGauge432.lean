import ActualOrdinaryJointPhysicalGaugeXMatrix432
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-! Actual original (9.9) completion Gsite/L0 with jtail=3.
True positive finite physical site Gram and exact telescoping
L0 Rtot=Gsite, using actual XR=I and exact fine projection.
No assumed completed gauge identity or selected covariance. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]

theorem actualOrdinaryJointSiteGPosDef432 (step:ActualOrdinaryHistoryStep):
    (actualOrdinaryJointSiteG432 (N:=N) step).PosDef:=by
  let R:=actualOrdinaryJointRFineMatrix432 N
  have hR:(Rᵀ*R).PosSemidef:=by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self R
  have hμ:0<(1/(step.L:ℝ))^2:=by positivity
  exact Matrix.PosDef.posSemidef_add hR (Matrix.PosDef.one.smul hμ)

theorem actualOrdinaryJointSiteTG432 (step:ActualOrdinaryHistoryStep):
    actualOrdinaryJointSiteT432 (N:=N) step*actualOrdinaryJointSiteG432 (N:=N) step=
      ((1/(step.L:ℝ))^2) • 1:=by
  unfold actualOrdinaryJointSiteT432
  rw [Matrix.smul_mul,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (actualOrdinaryJointSiteGPosDef432 (N:=N) step).isUnit)]

/-- Finite geometric sum times actual positive Gram, with the
last real µ²T³ term. The literal jtail=3 includes four powers. -/
theorem actualOrdinaryJointCompletionGeom432 (step:ActualOrdinaryHistoryStep):
    (∑i:Fin 4,(actualOrdinaryJointSiteT432 (N:=N) step)^i.val)*
      ((actualOrdinaryJointRFineMatrix432 N)ᵀ*actualOrdinaryJointRFineMatrix432 N)+
      ((1/(step.L:ℝ))^2) • (actualOrdinaryJointSiteT432 (N:=N) step)^3=
      actualOrdinaryJointSiteG432 (N:=N) step:=by
  let T:=actualOrdinaryJointSiteT432 (N:=N) step
  let G:=actualOrdinaryJointSiteG432 (N:=N) step
  let R:=actualOrdinaryJointRFineMatrix432 N
  have hTG:T*G=((1/(step.L:ℝ))^2) • 1:=actualOrdinaryJointSiteTG432 (N:=N) step
  have hR:Rᵀ*R=G-T*G:=by
    rw [hTG]
    unfold G actualOrdinaryJointSiteG432
    exact (add_sub_cancel_right _ _).symm
  change (∑i:Fin 4,T^i.val)*(Rᵀ*R)+((1/(step.L:ℝ))^2) • T^3=G
  rw [hR]
  have hTail:((1/(step.L:ℝ))^2) • T^3=T^3*(T*G):=by
    rw [hTG,Matrix.mul_smul,Matrix.mul_one]
  rw [hTail]
  norm_num [Fin.sum_univ_four]
  noncomm_ring

theorem actualOrdinaryJointCompletionGaugeFromActual432
    (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
    (cutC:Paper.Lattice M)(cutF:Paper.Lattice N)(lift:I→LiftVector)(r0:I)
    (σ:Paper.Lattice M→FrameOrder)
    (hcover:∀d:ActualFirstVariableOffsetChoice step.L step.J,∃x:I,
      lift x=actualFirstVariableOffset step.L step.J d)
    (hroot:lift r0=0)
    (read:ActualOrdinaryJointPatchRead432 step
      (actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover) cutF):
    let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
    actualOrdinaryJointCompletionL432 step data cutF read*
      actualOrdinaryJointRTotMatrix432 step data cutF read=
      actualOrdinaryJointSiteG432 (N:=N) step:=by
  dsimp
  let data:=actualOrdinaryPredictorDataFromPatches (N:=N) step hNM cutC lift r0 σ hcover
  unfold actualOrdinaryJointCompletionL432
  rw [Matrix.add_mul,Matrix.smul_mul]
  simp only [Matrix.mul_assoc]
  rw [actualOrdinaryJointPfineRtot432,
    actualOrdinaryJointXMatrixRtotFromActual432 step hNM cutC cutF lift r0 σ hcover hroot,
    Matrix.mul_one]
  exact actualOrdinaryJointCompletionGeom432 (N:=N) step

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOrdinaryJointCompletionGaugeFromActual432
