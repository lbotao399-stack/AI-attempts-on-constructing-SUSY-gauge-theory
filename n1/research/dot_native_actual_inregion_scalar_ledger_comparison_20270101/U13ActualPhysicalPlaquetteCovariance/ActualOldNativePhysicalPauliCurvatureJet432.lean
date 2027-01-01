import ActualOldNativePhysicalPauliColorGauge432
import ActualOldNativeCurvatureGaugeFlatDeltaRebound432
/-! Exact sign covariance of the original physical fine plaquette
DF column, including the original predecessor on negative signed
reads and the same stored-color insertion. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators
set_option maxHeartbeats 2500000
variable {n:ℕ}[NeZero n]
theorem actualOldNativePathJetZeroInput432(U:Config n)(X Y:Link n→Mat2)(x:Site n)(p:List Step):
    pathJet U X x p 0=pathJet U Y x p 0:=by
  induction p generalizing x with
  | nil=>rfl
  | cons s p ih=>
    rw [actualOldPathJetConsZero432,actualOldPathJetConsZero432,ih]
    cases s <;> simp [stepJet]
theorem actualOldNativePathJetOneNeg432(U:Config n)(X:Link n→Mat2)(x:Site n)(p:List Step):
    pathJet U (-X) x p 1= -pathJet U X x p 1:=by
  induction p generalizing x with
  | nil=>simp [pathJet]
  | cons s p ih=>
    rw [actualOldPathJetConsOne432,actualOldPathJetConsOne432,ih,
      actualOldNativePathJetZeroInput432 U (-X) X (stepEnd x s) p]
    cases s <;> simp [stepJet] <;> noncomm_ring

theorem actualOldNativePhysicalPauliColorCoeffNeg432(A:Mat2)(c:Fin 3):
    colorCoeff (-A) c= -colorCoeff A c:=by
  have h:=colorCoeff_smul (-1) A c
  simpa using h

theorem actualOldNativePhysicalPauliOneStored432(a c:Fin 3)(e:Link n):
    actualOldJetGaugeTangent432 (fun _=>actualOldNativePhysicalPauliHalfTurn432 a) (oneStoredColor e c)=
      if a=c then oneStoredColor e c else -oneStoredColor e c:=by
  funext l
  unfold actualOldJetGaugeTangent432 oneStoredColor
  by_cases hl:l=e
  · simp only [hl,if_true]
    rw [actualOldNativePhysicalPauliConjBasis432]
    unfold actualOldNativePhysicalPauliSign432
    by_cases h:a=c <;> simp [h]
  · by_cases h:a=c <;> simp [hl,h]

theorem actualOldNativePhysicalPauliCurvatureJet432(a:Fin 3)
    (U:Config n)(x:Site n)(μ ν:Fin 4)(e:Link n)(c d:Fin 3):
    actualNativeCurvatureJet (actualOldJetGaugeField432 (fun _=>actualOldNativePhysicalPauliHalfTurn432 a) U)
      x μ ν e c d=
      actualOldNativePhysicalPauliSign432 a c*actualOldNativePhysicalPauliSign432 a d*
        actualNativeCurvatureJet U x μ ν e c d:=by
  let g:=fun _:Site n=>actualOldNativePhysicalPauliHalfTurn432 a
  let p:=nativeSelectedFaceRoute μ ν
  have h:=congrArg (fun A:Mat2=>colorCoeff A d)
    (actualOldPathJetGaugeOne432 g U (oneStoredColor e c) x p)
  dsimp only [g] at h
  rw [actualOldNativePhysicalPauliOneStored432] at h
  rw [actualOldNativePhysicalPauliColorCoeff432] at h
  unfold actualNativeCurvatureJet
  change colorCoeff (pathJet (actualOldJetGaugeField432 g U) (oneStoredColor e c) x p 1) d=_
  by_cases hc:a=c
  · simp [hc] at h
    simpa [actualOldNativePhysicalPauliSign432,hc,p,g] using h
  · simp [hc,actualOldNativePathJetOneNeg432,actualOldNativePhysicalPauliColorCoeffNeg432] at h
    rw [actualOldNativePhysicalPauliSign432,if_neg hc,neg_one_mul]
    linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativePathJetOneNeg432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliOneStored432
#print axioms Step17Source.Occupied.Marked.actualOldNativePhysicalPauliCurvatureJet432
