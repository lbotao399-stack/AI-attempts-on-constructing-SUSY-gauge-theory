import ActualOldRawSignedPathTransport432
import ActualOldRegisteredCoarseBoundaryChord432
import ActualOldSignedPhysicalBoxReindex432
import ActualOldNativeSignedStoredField432

/-! Actual signed coarse boundary stored positive set. The four reads
are two edges on each of the two physical axes. Reflection exchanges
the transverse 0/1 edge choices; sorting axes exchanges the pairs.
No duplicate edges or independent noise value. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01
noncomputable section
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "H" => ActualFirstSignedChannel432
local notation "C" => RegisteredFace M.val
local notation "B" => RegisteredBond M.val

theorem actualOldSignedAdvancePaper432(cut:Paper.Lattice M)(h:H)(x:Site M.val)(i:Fin 4):
    siteEquiv M cut (actualOldSignedNativeOrientedStart432 cut h (advance x i))=
      siteEquiv M cut (actualOldSignedNativeOrientedStart432 cut h x)+
        (if h.2 i then Paper.unitStep (h.1 i) else -Paper.unitStep (h.1 i)):=by
  have he:=congrArg (siteEquiv M cut)
    (actualOldSignedNativePositiveEnd432 cut h x i)
  by_cases hi:h.2 i
  · simpa [hi,stepEnd,actualOldSignedPathStep432,advance_equal] using he
  · have hr:=advance_equal M cut
      (retreat (actualOldSignedNativeOrientedStart432 cut h x) (h.1 i)) (h.1 i)
    rw [advance_retreat] at hr
    simp [hi,stepEnd,actualOldSignedPathStep432] at he ⊢
    rw [he,hr]
    abel

def actualOldBoundaryPaperRead432(cut:Paper.Lattice M)(e:B):Paper.Lattice M×Fin 4:=
  (siteEquiv M cut e.1,e.2)

theorem actualOldBoundaryPaperReadInjective432(cut:Paper.Lattice M):
    Function.Injective (actualOldBoundaryPaperRead432 cut):=by
  intro e f hf
  exact Prod.ext ((siteEquiv M cut).injective (congrArg Prod.fst hf)) (congrArg Prod.snd hf)

/-- Four exact stored positive images, before optionally sorting
the two image axes. Let I=πi,J=πj,y the physical lower base.
For i-edge its transverse j offset is 1 iff that transverse j
side has the corresponding sign; analogously for j-edge. -/
theorem actualOldSignedBoundaryPaperTable432(cut:Paper.Lattice M)(h:H)(q:C)(k:Fin 4):
    let i:=orderedFaceAxis q.2 0
    let j:=orderedFaceAxis q.2 1
    let I:=h.1 i
    let J:=h.1 j
    let y:=siteEquiv M cut (actualOldSignedNativeFace432 cut h q).1
    actualOldBoundaryPaperRead432 cut
      (actualOldOrdinarySignedNativeStored432 cut h (actualOldCoarseBoundaryRead432 q k))=
      ![(y+(if h.2 j then 0 else Paper.unitStep J),I),
        (y+(if h.2 i then Paper.unitStep I else 0),J),
        (y+(if h.2 j then Paper.unitStep J else 0),I),
        (y+(if h.2 i then 0 else Paper.unitStep I),J)] k:=by
  dsimp only
  have hy:=actualOldSignedNativeFaceLowerRead432 cut h q
  fin_cases k
  all_goals
    apply Prod.ext
    · simp only [actualOldBoundaryPaperRead432,actualOldCoarseBoundaryRead432,
        Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
        actualOldSignedNativeStoredStart432,hy,actualOldSignedPhysicalFaceLower432,
        actualOldSignedNativeOrientedStart432,Equiv.apply_symm_apply]
      by_cases hi:h.2 (orderedFaceAxis q.2 0) <;>
        by_cases hj:h.2 (orderedFaceAxis q.2 1) <;>
        simp [hi,hj,actualOldSignedAdvancePaper432,actualOldSignedNativeOrientedStart432] <;> abel
    · simp [actualOldBoundaryPaperRead432,actualOldCoarseBoundaryRead432,actualOldSignedNativeStoredAxis432]

theorem actualOldSignedPhysicalBoundarySet432(cut:Paper.Lattice M)(h:H)(q:C):
    (actualOldCoarseBoundarySet432 q).image (actualOldSignedNativeStoredEquiv432 cut h)=
      actualOldCoarseBoundarySet432 (actualOldSignedNativeFace432 cut h q):=by
  classical
  -- Both sides have the same four actual positive stored reads.
  apply Finset.image_injective (actualOldBoundaryPaperReadInjective432 cut)
  ext e
  simp only [actualOldCoarseBoundarySet432,Finset.image_image,Finset.mem_image,Finset.mem_univ,true_and,
    Function.comp_apply]
  rcases actualOldSignedPlaneOrder432 h q.2 with ⟨h0,h1⟩|⟨h0,h1⟩
  all_goals
    have hf0:orderedFaceAxis (actualOldSignedNativeFace432 cut h q).2 0= _:=h0
    have hf1:orderedFaceAxis (actualOldSignedNativeFace432 cut h q).2 1= _:=h1
    by_cases hi:h.2 (orderedFaceAxis q.2 0) <;>
      by_cases hj:h.2 (orderedFaceAxis q.2 1)
    all_goals
      simp [actualOldSignedNativeStoredEquiv432,actualOldSignedBoundaryPaperTable432,
        actualOldBoundaryPaperRead432,actualOldCoarseBoundaryRead432,advance_equal,hf0,hf1,hi,hj,
        Fin.exists_fin_succ]
      tauto
end
end Step17Source.Occupied.Marked
