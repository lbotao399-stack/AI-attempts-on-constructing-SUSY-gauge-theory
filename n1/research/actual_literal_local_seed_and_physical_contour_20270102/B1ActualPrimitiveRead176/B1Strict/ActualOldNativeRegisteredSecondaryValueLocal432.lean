import ActualOldNativeRegisteredPathValueLocal432
import ActualOldNativeRegisteredFaceValueLocal432
/-! Actual same-level ell/ellc transported secondary curvature values.
Every true cut-admitted lifted path and its terminal physical face
reads are included, whether numerical ell happens to vanish or not. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualPhysicalRowsBuild851
 XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeSignedRootedPredictor851
 XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeGroupedPathPrice851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1000000
variable {n:ℕ}[NeZero n]
def actualOldNativeCutReachedSites432(R:ℕ)(x:Site n):Finset (Site n):=by
  classical
  exact ((Finset.univ:Finset (Fin 4→Fin (2*R+1))).filter (fun u=>
    (canonicalRoute (boundedLiftVector R u)).length≤R)).image (fun u=>endSigned x (canonicalRoute (boundedLiftVector R u)))
def actualOldNativeCutReachedFaceReads432(R:ℕ)(x:Site n):Finset (Link n):=by
  classical
  exact (Finset.univ.filter (fun f:RegisteredFace n=>f.1∈actualOldNativeCutReachedSites432 R x)).biUnion actualOldNativeRegisteredFaceValueReads432

def actualOldNativeRegisteredSecondaryReadSet432(R:ℕ)(f:RegisteredFace n):Finset (Link n):=
  actualOldNativeRegisteredFaceValueReads432 f∪actualOldNativeCutCanonicalPathReads432 R f.1∪actualOldNativeCutReachedFaceReads432 R f.1

theorem actualOldNativeCanonicalGaugeOutsideReached432{A B:Type}(F:FlatSymbol A B)(U:Config n)(R:ℕ)(x y:Site n)(a:A)(b:B)(ca cb:Fin 3)
    (hy:y∉actualOldNativeCutReachedSites432 R x):actualCanonicalGaugeCoefficient F U R x y a b ca cb=0:=by
  classical
  unfold actualCanonicalGaugeCoefficient
  apply Finset.sum_eq_zero
  intro u _
  dsimp only
  rw [if_neg]
  intro h
  exact hy (Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.1⟩,h.2⟩)

theorem actualOldNativeRegisteredSecondaryValueLocal432(F:FlatSymbol HistTwo HistTwo)(U V:Config n)(R:ℕ)(f:RegisteredFace n)(c:Fin 3)
    (h:∀l∈actualOldNativeRegisteredSecondaryReadSet432 R f,U l=V l):
    (∑j:RegisteredFace n×Fin 3,actualCanonicalGaugeCoefficient F U R f.1 j.1.1 f.2 j.1.2 c j.2*
      faceK U j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2)=
    ∑j:RegisteredFace n×Fin 3,actualCanonicalGaugeCoefficient F V R f.1 j.1.1 f.2 j.1.2 c j.2*
      faceK V j.1.1 (orderedFaceAxis j.1.2 0) (orderedFaceAxis j.1.2 1) j.2:=by
  classical
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj:j.1.1∈actualOldNativeCutReachedSites432 R f.1
  · have he:=actualOldNativeCanonicalGaugeValueLocal432 F U V R f.1 j.1.1 f.2 j.1.2 c j.2
      (fun l hl=>h l (Finset.mem_union_left _ (Finset.mem_union_right _ hl)))
    have hf:=actualOldNativeRegisteredFaceKValueLocal432 U V j.1 j.2 (fun l hl=>h l
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩,hl⟩)))
    rw [he,hf]
  · rw [actualOldNativeCanonicalGaugeOutsideReached432 F U R f.1 j.1.1 f.2 j.1.2 c j.2 hj,
        actualOldNativeCanonicalGaugeOutsideReached432 F V R f.1 j.1.1 f.2 j.1.2 c j.2 hj,zero_mul,zero_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCanonicalGaugeOutsideReached432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredSecondaryValueLocal432
