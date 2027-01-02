import ExactContacts.Patterns
import ExactContacts.ChiralJets

/-!
# A retraction fixing the entire nested and odd-return subspace

Outside that subspace use the existing nearest grouped representative
of each word. This changes neither the engineering weight nor the
classical field, and requires no choice of preferred lattice axes.
-/

noncomputable section
open scoped Classical
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

def chooseRows : Raw →ₗ[ℂ] Raw :=
  Wick.onLists fun l => if retained l then word l else best (word l)

theorem choose_word (l : List Factor) :
    chooseRows (word l) = if retained l then word l else best (word l) :=
  Wick.on_letters (fun u => if retained u then word u else best (word u)) l

theorem choose_class (P : Raw) : classicalZero.mkQ (chooseRows P) = classicalZero.mkQ P := by
  induction P using by_words with
  | word l =>
    change classicalZero.mkQ (chooseRows (word l)) = classicalZero.mkQ (word l)
    rw [choose_word]
    split
    · rfl
    exact best_class _
  | add P Q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | smul c P hp => rw [map_smul,map_smul,map_smul,hp]

theorem choose_fixed {P : Raw} (h : P ∈ retainedSpace) : chooseRows P = P := by
  unfold retainedSpace at h
  induction h using Submodule.span_induction with
  | mem Q t =>
    obtain ⟨l,a,rfl⟩ := t
    rw [choose_word,if_pos a]
  | zero => rw [map_zero]
  | add P Q _ _ u v => rw [map_add,u,v]
  | smul c P _ u => rw [map_smul,u]

theorem choose_inside (P : Raw) : chooseRows P ∈ retainedSpace := by
  induction P using by_words with
  | word l =>
    change chooseRows (word l) ∈ retainedSpace
    rw [choose_word]
    split
    · next h => exact Submodule.subset_span ⟨l,h,rfl⟩
    exact grouped_le (slice_grouped _ (best_word l).inside)
  | add P Q u v => rw [map_add]; exact add_mem u v
  | smul c P u => rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem choose_iff (P : Raw) : chooseRows P = P ↔ P ∈ retainedSpace :=
  ⟨fun h => h ▸ choose_inside P,choose_fixed⟩

theorem choose_dim {k : ℕ} {P : Raw} (h : P ∈ rawDim k) : chooseRows P ∈ rawDim k := by
  unfold rawDim at h
  induction h using Submodule.span_induction with
  | mem Q t =>
    obtain ⟨l,z,b,rfl⟩ := t
    rw [choose_word]
    split
    · exact Submodule.subset_span ⟨l,z,b,rfl⟩
    exact slice_raw (positive z) b (best_word l).inside
  | zero => rw [map_zero]; exact zero_mem _
  | add P Q _ _ u v => rw [map_add]; exact add_mem u v
  | smul c P _ u => rw [map_smul]; exact Submodule.smul_mem _ _ u

theorem choose_extent {m : List Mark} {P : Raw} (a : P ∈ extent m) :
    chooseRows P = if admissible m then P else best P := by
  unfold extent at a
  induction a using Submodule.span_induction with
  | mem Q w =>
    obtain ⟨l,rfl,rfl⟩ := w
    exact choose_word l
  | zero => simp
  | add P Q _ _ h k => rw [map_add,h,k,map_add]; split <;> rfl
  | smul c P _ h => rw [map_smul,h,map_smul]; split <;> rfl

theorem choose_action {σ : ℂ →+* ℂ} {T : Raw →ₛₗ[σ] Raw}
    [RingHomCompTriple σ σ (RingHom.id ℂ)] {r : Bool} {e : Axes}
    (a : LetterAction T r e) (s : Stable T) (P : Raw) :
    chooseRows (T P) = T (chooseRows P) := by
  induction P using by_words with
  | word l =>
    change chooseRows (T (word l)) = T (chooseRows (word l))
    rw [choose_extent (a.word_image l),choose_word,s.commute]
    simp only [sequence_iff,apply_ite T]
  | add P Q h k => rw [map_add,map_add,map_add,map_add,h,k]
  | smul c P h => rw [map_smulₛₗ,map_smul,map_smul,map_smulₛₗ,h]

end ExactContacts
