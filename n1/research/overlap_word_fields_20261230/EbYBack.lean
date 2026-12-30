import EbYShift
import EbYRate
import FdOsRetreat

/-! Every finite collection of positive words admits a common smaller shift. -/
noncomputable section
open Filter Topology Set
open scoped NNReal
open GoT GoT.Theory FieldReconstruction OsReflection
namespace SlabTransfer
variable {I : Type} {C : ℝ≥0 → I → I}

theorem common (r : Retreat C) (x : I →₀ ℂ) :
    ∀ᶠ n : ℕ in atTop, ∃ u, shift C (step n) u = x := by
  refine generate (P := fun z => ∀ᶠ n : ℕ in atTop, ∃ u, shift C (step n) u = z)
    ?_ ?_ ?_ ?_ x
  · exact Eventually.of_forall fun _ => ⟨0,map_zero _⟩
  · intro u v a b
    filter_upwards [a,b] with n p q
    obtain ⟨z,rfl⟩ := p
    obtain ⟨w,rfl⟩ := q
    exact ⟨z+w,map_add _ _ _⟩
  · intro c u a
    filter_upwards [a] with n p
    obtain ⟨z,rfl⟩ := p
    exact ⟨c • z,map_smul _ _ _⟩
  · intro i
    obtain ⟨t,j,h,e⟩ := r.2 i
    filter_upwards [step_zero.eventually (gt_mem_nhds (show 0 < (t : ℝ) from h))] with n q
    refine ⟨atom (C (t - step n) j),?_⟩
    rw [shift_atom,r.1,add_tsub_cancel_of_le (show step n ≤ t from le_of_lt q),e]

theorem retreat_words {L : Type} {R : Alphabet L} (M : Motion R) (C : ℝ≥0 → Word R → Word R)
    (h : ∀ t w, (C t w).val = OsReflection.translate M (time t) w.val) : Retreat C := by
  refine ⟨fun s t i => Subtype.ext ?_,retreat M C h⟩
  rw [h,h,h,add_shift,NNReal.coe_add,time_add]

#print axioms SlabTransfer.common
#print axioms SlabTransfer.retreat_words
end SlabTransfer
