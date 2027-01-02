import ActualOldNativeAnnularFineArcJet432
import OriginalActualPhysicalRowsBuild851
import OriginalActualNativeSignedPathStokes948
/-! Literal original fine face curvature, not a replacement signed
plaquette. Same physical elementary loop and all one-hot original
DF columns in the actual fine Taylor bound. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowsBuild851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix.Norms.L2Operator
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAnnularFineFaceRoute432(U:Config n)(x:Site n)(μ ν:Fin 4):
    signedTransport U x (nativeSelectedFaceRoute μ ν)=plaquetteGroup U x μ ν:=by
  simp only [nativeSelectedFaceRoute,signedTransport,stepUnit,stepEnd]
  rw [←XuGap.ActualNativeSignedPathStokes948.advance_retreat_comm (advance x μ) μ ν,
    retreat_advance,retreat_advance]
  unfold plaquetteGroup
  group

theorem actualOldNativeAnnularPhysicalFineTaylor432:
    ∃D:ℝ,1≤D∧∀(N:ℕ+)[NeZero N.val],∀(U:Config N.val)(w:ActualFrameInput N.val)
      (x:Site N.val)(μ ν:Fin 4)(c:Fin 3),
      |faceK (actualOldPhysicalInsertedField432 U w) x μ ν c-faceK U x μ ν c-
        (∑q:ActualOldDirectCol432 N,w q*actualNativeCurvatureJet U x μ ν q.1 q.2 c)|≤
          ‖rawTopColorCoeffCLM432 c‖*(4*D)^2*‖w‖^2:=by
  obtain ⟨D,hD,hJ⟩:=actualOldNativeAnnularFineArcTaylor432
  refine ⟨D,hD,?_⟩
  intro N _ U w x μ ν c
  have h:=hJ N U w x μ ν c
  dsimp only at h
  rw [actualOldNativeAnnularFramePathGroup432,actualOldNativeAnnularFramePathGroup432,
    actualOldNativeAnnularFineFaceRoute432,actualOldNativeAnnularFineFaceRoute432,
    one_smul,zero_smul,actualOldPhysicalInsertedFieldZero432] at h
  exact h
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularFineFaceRoute432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAnnularPhysicalFineTaylor432
