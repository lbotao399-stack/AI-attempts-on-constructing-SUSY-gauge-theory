import ActualRegisteredPositiveFaceCore432
import OriginalActualNativeSelectorCut851
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
noncomputable section
variable {n:ℕ}[NeZero n]
def registeredFaceDistance (x y:RegisteredFace n):ℝ:=
  XuGap.ActualNativeFaceSelectorBall851.nativeSupDist
    (toNativeSite y.1) (toNativeSite x.1)
end
end Step17Source.Occupied.HardTwo
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSelectorCut851 XuGap.ActualU1GaugeAdmissionU01
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldRegisteredFaceReads432(p:RegisteredFace n):Finset (Link n):=
  {(p.1,orderedFaceAxis p.2 0),
   (advance p.1 (orderedFaceAxis p.2 0),orderedFaceAxis p.2 1),
   (advance p.1 (orderedFaceAxis p.2 1),orderedFaceAxis p.2 0),
   (p.1,orderedFaceAxis p.2 1)}

def actualOldRegisteredFaceGroup432(U:Config n)(p:RegisteredFace n):SU2:=
  plaquetteGroup U p.1 (orderedFaceAxis p.2 0) (orderedFaceAxis p.2 1)

theorem actualOldRegisteredFaceReadEq432(U V:Config n)(p:RegisteredFace n)
    (h:∀e∈actualOldRegisteredFaceReads432 p,U e=V e):
    actualOldRegisteredFaceGroup432 U p=actualOldRegisteredFaceGroup432 V p:=by
  let i:=orderedFaceAxis p.2 0
  let j:=orderedFaceAxis p.2 1
  have h1:=h (p.1,i) (by simp [actualOldRegisteredFaceReads432,i])
  have h2:=h (advance p.1 i,j) (by simp [actualOldRegisteredFaceReads432,i,j])
  have h3:=h (advance p.1 j,i) (by simp [actualOldRegisteredFaceReads432,i,j])
  have h4:=h (p.1,j) (by simp [actualOldRegisteredFaceReads432,j])
  change plaquetteGroup U p.1 i j=plaquetteGroup V p.1 i j
  unfold plaquetteGroup
  simp only [h1,h2,h3,h4]

def actualOldSelectorPotentialFaces432(t rsel:ℝ)(p:RegisteredFace n):Finset (RegisteredFace n):=by
  classical
  exact Finset.univ.filter (fun q=>t*Real.exp (registeredFaceDistance p q/rsel)<2)

def actualOldSelectorTestReads432(t rsel:ℝ)(p:RegisteredFace n):Finset (Link n):=
  (actualOldSelectorPotentialFaces432 t rsel p).biUnion actualOldRegisteredFaceReads432

theorem actualOldSelectorStructuralReadEq432(U V:Config n)(t rsel:ℝ)(p:RegisteredFace n)
    (h:∀e∈actualOldSelectorTestReads432 t rsel p,U e=V e):
    retained t rsel registeredFaceDistance (fun q=>chord (actualOldRegisteredFaceGroup432 U q)) p=
    retained t rsel registeredFaceDistance (fun q=>chord (actualOldRegisteredFaceGroup432 V q)) p:=by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [retained_iff]
  constructor <;> intro h0 q
  · by_cases hq:t*Real.exp (registeredFaceDistance p q/rsel)<2
    · have he:=actualOldRegisteredFaceReadEq432 U V q (fun e he=>h e
        (Finset.mem_biUnion.mpr ⟨q,by simp [actualOldSelectorPotentialFaces432,hq],he⟩))
      rw [←he]
      exact h0 q
    · exact (actualCompactChordBound _).trans (le_of_not_gt hq)
  · by_cases hq:t*Real.exp (registeredFaceDistance p q/rsel)<2
    · have he:=actualOldRegisteredFaceReadEq432 U V q (fun e he=>h e
        (Finset.mem_biUnion.mpr ⟨q,by simp [actualOldSelectorPotentialFaces432,hq],he⟩))
      rw [he]
      exact h0 q
    · exact (actualCompactChordBound _).trans (le_of_not_gt hq)
end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldRegisteredFaceReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldSelectorStructuralReadEq432
