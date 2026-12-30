import ToVGClaim
import OsTranslate

/-! Deleting one letter and translating the remainder preserves strict separation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped NNReal
open GoT OsReflection
namespace GapWords
variable {L : Type} {R : Alphabet L}

theorem shift_earlier (M : Motion R) {a b : L} (x : E4) (h : earlier R a b) :
    earlier R (M.move x a) (M.move x b) := by
  unfold earlier
  rw [M.foot,M.foot]
  rintro _ ⟨y,u,rfl⟩ _ ⟨z,v,rfl⟩
  exact add_lt_add_left (h y u z v) _

theorem retreat (M : Motion R) (C : ℝ≥0 → Word R → Word R) (U : L → Prop)
    (s : ∀ t w, (C t w).val = translate M (time t) w.val)
    (k : ∀ t a, U a → U (M.move (time t) a)) (w : Word R) (j : separated R U w)
    (t : ℝ≥0) (b : ∀ a ∈ w.val, ∀ x ∈ R.foot a, (t : ℝ) < x 0) :
    ∃ u : Word R, (C t u).val = w.val ∧ separated R U u ∧ u.val.length = w.val.length := by
  have a : Right R (translate M (time (-t)) w.val) := by
    refine ⟨M.admits _ _ w.property.1,?_⟩
    intro v hv
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
    rw [M.foot]
    refine ⟨(w.property.2 d hd).1.image (continuous_const.add continuous_id),?_⟩
    rintro _ ⟨x,hx,rfl⟩
    simp only [time,PiLp.add_apply,EuclideanSpace.single_apply,ite_true]
    linarith [b d hd x hx]
  refine ⟨⟨_,a⟩,?_,⟨?_,?_⟩,List.length_map _⟩
  · rw [s]
    change translate M (time t) (translate M (time (-t)) w.val) = _
    rw [add_shift,← time_add,add_neg_cancel,time_zero,zero_shift]
  · intro v hv
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
    rw [M.foot]
    exact ⟨k _ _ (j.1 d hd).1,(j.1 d hd).2.image _⟩
  · exact j.2.map _ fun _ _ e => e.imp (shift_earlier M _) (shift_earlier M _)

#print axioms GapWords.shift_earlier
#print axioms GapWords.retreat
end GapWords
