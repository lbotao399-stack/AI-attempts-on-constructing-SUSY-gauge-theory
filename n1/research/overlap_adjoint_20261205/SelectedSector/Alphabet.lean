import SelectedSector.Words
import XuGap.ActualCommonRNPrimitiveRoster

/-! A single alphabet for countably many compact lists. Register all
finite strings in their original order, with the empty string at zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


variable {ι : Type} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {S : JointSpectrum H} {F : ContinuumFields S.resolution ι}

theorem alphabet {ι : Type} [Nonempty ι] (r : ℕ → List ι) :
    ∃ A : ℕ → ι, ∀ i, ∃ w : List ℕ, w.map A = r i := by
  classical
  let d := Classical.arbitrary ι
  let A : ℕ → ι := fun k =>
    let p := (Encodable.decode (α:=ℕ × ℕ) k).getD (0,0)
    ((r p.1)[p.2]?).getD d
  refine ⟨A,fun i => ?_⟩
  have h (x : ι) (hx : x ∈ r i) : ∃ n, A n = x := by
    obtain ⟨n,hn⟩ := List.mem_iff_getElem?.mp hx
    exact ⟨Encodable.encode (i,n),by simp [A,Encodable.encodek,hn]⟩
  suffices aux : ∀ l : List ι, (∀ x ∈ l, ∃ n, A n = x) → ∃ w : List ℕ, w.map A = l from
    aux _ h
  intro l
  induction l with
  | nil => exact fun _ => ⟨[],rfl⟩
  | cons x l ih =>
    intro hl
    obtain ⟨n,rfl⟩ := hl x List.mem_cons_self
    obtain ⟨w,hw⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    exact ⟨n::w,by rw [List.map_cons,hw]⟩

def wordIndex (w : List ℕ) : ℕ := Encodable.encode (([]:List ℕ),Encodable.encode w)

theorem wordIndex_nil : wordIndex [] = 0 := by
  rw [wordIndex,Encodable.encode_prod_val,Encodable.encode_list_nil]
  rfl

def wordBase (A : ℕ → ActualGroundAtom F) (i : ℕ) : H :=
  value F (((Encodable.decode (α:=List ℕ) i).getD []).map A)

theorem wordBase_zero (A : ℕ → ActualGroundAtom F) : wordBase A 0 = F.vacuum := by
  rw [← Encodable.encode_list_nil (α:=ℕ)]
  simp only [wordBase,Encodable.encodek]
  rfl

theorem wordBase_read (A : ℕ → ActualGroundAtom F) (B : ℕ → H →L[ℂ] H) (w : List ℕ) :
    actualRNPrimitiveRoster (wordBase A) B (wordIndex w) = value F (w.map A) := by
  rw [wordIndex,actualRNPrimitiveRoster_code]
  change wordBase A (Encodable.encode w) = _
  simp only [wordBase,Encodable.encodek]
  rfl

def wordStep (i : ℕ) : ℕ × List ℕ :=
  (Encodable.decode i).getD (0,[])

theorem wordStep_read (n : ℕ) (w : List ℕ) : wordStep (Encodable.encode (n,w)) = (n,w) := by
  simp [wordStep,Encodable.encodek]

theorem wordBase_rapid (A : ℕ → ActualGroundAtom F) (B : ℕ → H →L[ℂ] H) (w : List ℕ) :
    S.resolution.Rapid (actualRNPrimitiveRoster (wordBase A) B (wordIndex w)) := by
  rw [wordBase_read]
  exact (F.word (words F (w.map A))).property

theorem wordBase_cons (A : ℕ → ActualGroundAtom F) (B : ℕ → H →L[ℂ] H) (n : ℕ) (w : List ℕ) :
    ((F.smear (A n).i (A n).f).act
      ⟨_,wordBase_rapid A B w⟩ : H) =
    actualRNPrimitiveRoster (wordBase A) B (wordIndex (n::w)) := by
  have h : (⟨_,wordBase_rapid A B w⟩ : S.resolution.smooth) =
      F.word (words F (w.map A)) := Subtype.ext (wordBase_read A B w)
  rw [h,wordBase_read]
  rfl

#print axioms XuGap.SelectedSector.alphabet
#print axioms XuGap.SelectedSector.wordIndex
#print axioms XuGap.SelectedSector.wordIndex_nil
#print axioms XuGap.SelectedSector.wordBase
#print axioms XuGap.SelectedSector.wordBase_zero
#print axioms XuGap.SelectedSector.wordBase_read
#print axioms XuGap.SelectedSector.wordStep
#print axioms XuGap.SelectedSector.wordStep_read
#print axioms XuGap.SelectedSector.wordBase_rapid
#print axioms XuGap.SelectedSector.wordBase_cons
end XuGap.SelectedSector
