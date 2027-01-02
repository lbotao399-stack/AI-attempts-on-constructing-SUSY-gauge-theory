import ActualOldNativeRegisteredPathValueLocal432
import OriginalActualPhysicalRowsBuild851
/-! Literal original six-row plaquette/face value reads. Every positive
stored edge of each registered face remains in the determining set. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualPhysicalRowsBuild851 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldNativeRegisteredFaceValueReads432(f:RegisteredFace n):Finset (Link n):=
  actualOldNativeRawFaceStoredReads432 f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)

theorem actualOldNativeRegisteredFaceGroupValueLocal432(U V:Config n)(f:RegisteredFace n)
    (h:∀l∈actualOldNativeRegisteredFaceValueReads432 f,U l=V l):
    plaquetteGroup U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)=
      plaquetteGroup V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1):=by
  let x:=f.1
  let μ:=orderedFaceAxis f.2 0
  let ν:=orderedFaceAxis f.2 1
  have hh(l:Link n)(hl:l∈actualOldNativeRawFaceStoredReads432 x μ ν):U l=V l:=h l hl
  change plaquetteGroup U x μ ν=plaquetteGroup V x μ ν
  unfold plaquetteGroup
  rw [hh (x,μ) (by simp [actualOldNativeRawFaceStoredReads432]),
      hh (advance x μ,ν) (by simp [actualOldNativeRawFaceStoredReads432]),
      hh (advance x ν,μ) (by simp [actualOldNativeRawFaceStoredReads432]),
      hh (x,ν) (by simp [actualOldNativeRawFaceStoredReads432])]

theorem actualOldNativeRegisteredFaceKValueLocal432(U V:Config n)(f:RegisteredFace n)(c:Fin 3)
    (h:∀l∈actualOldNativeRegisteredFaceValueReads432 f,U l=V l):
    faceK U f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c=
    faceK V f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1) c:=by
  unfold faceK
  rw [actualOldNativeRegisteredFaceGroupValueLocal432 U V f h]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFaceGroupValueLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFaceKValueLocal432
