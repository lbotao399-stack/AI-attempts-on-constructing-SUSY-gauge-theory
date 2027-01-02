import ActualOldNativeSameLevelStructuralEntryRead432
import ActualOldRegisteredSelectorStructuralReads432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
def actualOldNativeRegisteredFineSecondaryReads432(R:ℕ)(p:RegisteredFace n):Finset (Link n):=by
  classical
  exact (Finset.univ.filter (fun q:RegisteredFace n=>actualOldSameLevelPossible432 R p.1 q.1)).biUnion
      (fun q=>actualOldSameLevelEntryReads432 R p.1 q.1∪actualOldRegisteredFaceReads432 q)

-- Exact literal positive original ell entry, true HistTwo and color labels.
def actualOldNativeRegisteredFineEll432(F:FlatSymbol HistTwo HistTwo)(U:Config n)(R:ℕ):
    Matrix (RegisteredFace n×Fin 3) (RegisteredFace n×Fin 3) ℝ:=
  fun a b=>actualCanonicalGaugeCoefficient F U R a.1.1 b.1.1 a.1.2 b.1.2 a.2 b.2

-- Direct source from the SECOND actual physical fine component (10.7).
def actualOldNativeRegisteredFineSecondary432(F:FlatSymbol HistTwo HistTwo)(U:Config n)(R:ℕ)
    (p:RegisteredFace n)(c:Fin 3):ℝ:=
  ((actualOldNativeRegisteredFineEll432 F U R)*ᵥ
    (fun q:RegisteredFace n×Fin 3=>curvature (actualOldRegisteredFaceGroup432 U q.1) q.2)) (p,c)

theorem actualOldNativeRegisteredFineSecondaryReadEq432(F:FlatSymbol HistTwo HistTwo)
    (U V:Config n)(R:ℕ)(p:RegisteredFace n)(c:Fin 3)
    (h:∀e∈actualOldNativeRegisteredFineSecondaryReads432 R p,U e=V e):
    actualOldNativeRegisteredFineSecondary432 F U R p c=
      actualOldNativeRegisteredFineSecondary432 F V R p c:=by
  classical
  unfold actualOldNativeRegisteredFineSecondary432 actualOldNativeRegisteredFineEll432 Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro q hq
  dsimp
  by_cases hp:actualOldSameLevelPossible432 R p.1 q.1.1
  · have hU:∀e∈actualOldSameLevelEntryReads432 R p.1 q.1.1,U e=V e:=by
      intro e he
      apply h e
      exact Finset.mem_biUnion.mpr ⟨q.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,
        Finset.mem_union_left _ he⟩
    have hV:∀e∈actualOldRegisteredFaceReads432 q.1,U e=V e:=by
      intro e he
      apply h e
      exact Finset.mem_biUnion.mpr ⟨q.1,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,
        Finset.mem_union_right _ he⟩
    rw [actualOldSameLevelEntryReadEq432 F U V R p.1 q.1.1 p.2 q.1.2 c q.2 hU,
      actualOldRegisteredFaceReadEq432 U V q.1 hV]
  · rw [actualOldSameLevelEntryStructuralZero432 F U R p.1 q.1.1 p.2 q.1.2 c q.2 hp,
      actualOldSameLevelEntryStructuralZero432 F V R p.1 q.1.1 p.2 q.1.2 c q.2 hp]
    simp
theorem actualOldNativeRegisteredFineSecondaryInputEq432 (F:FlatSymbol HistTwo HistTwo)
    (U:Config n)(R:ℕ)(p:RegisteredFace n)(c:Fin 3):
    ((actualOldNativeRegisteredFineEll432 F U R)*ᵥ
      (fun q:RegisteredFace n×Fin 3=>faceK U q.1.1 (orderedFaceAxis q.1.2 0)
        (orderedFaceAxis q.1.2 1) q.2)) (p,c)=
    actualOldNativeRegisteredFineSecondary432 F U R p c:=rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineSecondaryReadEq432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFineSecondaryInputEq432
