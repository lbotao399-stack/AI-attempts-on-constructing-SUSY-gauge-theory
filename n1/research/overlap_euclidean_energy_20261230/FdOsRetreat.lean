import FdOsClaim
import OsTranslate

/-!
# Every positive word is the image of another word at a strictly positive time
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorValue ChiralValues
open scoped NNReal
open OsReflection
namespace FieldReconstruction
variable {T : Theory}

theorem letter_margin (s : Set E4) (c : IsCompact s) (p : ∀ x ∈ s, 0 < x 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ x ∈ s, t < x 0 := by
  rcases s.eq_empty_or_nonempty with h | h
  · exact ⟨1,one_pos,by simp [h]⟩
  have f : Continuous (fun x : E4 => x 0) := by fun_prop
  obtain ⟨y,k,a⟩ := c.exists_isMinOn h f.continuousOn
  exact ⟨y 0 / 2,half_pos (p y k),fun x hx => (half_lt_self (p y k)).trans_le (a hx)⟩

theorem word_margin {L : Type} (R : Alphabet L) (w : List L)
    (h : ∀ a ∈ w, IsCompact (R.foot a) ∧ ∀ x ∈ R.foot a, 0 < x 0) :
    ∃ t : ℝ, 0 < t ∧ ∀ a ∈ w, ∀ x ∈ R.foot a, t < x 0 := by
  induction w with
  | nil => exact ⟨1,one_pos,by simp⟩
  | cons a w ih =>
    obtain ⟨c,p⟩ := h a List.mem_cons_self
    obtain ⟨s,hs,b⟩ := letter_margin _ c p
    obtain ⟨t,ht,q⟩ := ih fun d k => h d (List.mem_cons_of_mem a k)
    refine ⟨min s t,lt_min hs ht,?_⟩
    intro d k x hx
    rcases List.mem_cons.mp k with rfl | i
    · exact (min_le_left _ _).trans_lt (b x hx)
    · exact (min_le_right _ _).trans_lt (q d i x hx)

theorem retreat : RetreatClaim := by
  intro L R M C g w
  obtain ⟨t,h,k⟩ := word_margin R w.val w.property.2
  have a : Right R (OsReflection.translate M (time (-t)) w.val) := by
    refine ⟨M.admits _ _ w.property.1,?_⟩
    intro b j
    obtain ⟨e,d,rfl⟩ := List.mem_map.mp j
    rw [M.foot]
    refine ⟨(w.property.2 e d).1.image (continuous_const.add continuous_id),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    simp only [time,PiLp.add_apply,EuclideanSpace.single_apply,ite_true]
    linarith [k e d x hx]
  refine ⟨⟨t,h.le⟩,⟨_,a⟩,h,Subtype.ext ?_⟩
  rw [g]
  change OsReflection.translate M (time t) (OsReflection.translate M (time (-t)) w.val) = _
  rw [add_shift,← time_add,add_neg_cancel,time_zero,zero_shift]

#print axioms FieldReconstruction.letter_margin
#print axioms FieldReconstruction.word_margin
#print axioms FieldReconstruction.retreat
end FieldReconstruction
