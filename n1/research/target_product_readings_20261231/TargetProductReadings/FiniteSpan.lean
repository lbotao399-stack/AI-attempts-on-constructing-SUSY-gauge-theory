import TargetProductReadings.PatchCover

/-! Pointwise multiplication by a pure tensor preserves the linear combinations generated on ordered rectangles. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section

open Paper

variable {k : ℕ}

inductive Built : TestSpace (Sites k) → Prop where
  | zero : Built 0
  | atom (b : Factors k) (h : Cuts b) : Built (Boundary.tensor b)
  | sub {a b} (ha : Built a) (hb : Built b) : Built (a - b)

theorem Built.add {a b : TestSpace (Sites k)} (ha : Built a) (hb : Built b) :
    Built (a + b) := by
  simpa only [zero_sub,sub_neg_eq_add] using ha.sub (Built.zero.sub hb)

theorem Built.multiply {a : TestSpace (Sites k)} (ha : Built a) (b : Factors k) :
    ∃ f : TestSpace (Sites k), Built f ∧ ∀ y, f y = a y * Boundary.tensor b y := by
  induction ha with
  | zero => exact ⟨0,Built.zero,fun _ => (zero_mul _).symm⟩
  | atom u hu => exact ⟨_,Built.atom _ (hu.multiply b),tensor_mul u b⟩
  | sub _ _ ia ib =>
    obtain ⟨f,hf,ef⟩ := ia
    obtain ⟨g,hg,eg⟩ := ib
    refine ⟨f-g,hf.sub hg,fun y => ?_⟩
    rw [sub_apply,ef,eg,sub_apply,sub_mul]

theorem join_patches (s : Finset (Factors k)) (hs : ∀ u ∈ s, Cuts u) :
    ∃ a : TestSpace (Sites k), Built a ∧ ∀ y, (∃ u ∈ s, Boundary.tensor u y = 1) → a y = 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Built.zero,fun _ h => by simp at h⟩
  | @insert b s _ ih =>
    obtain ⟨a,ha,hcov⟩ := ih (fun u hu => hs u (Finset.mem_insert_of_mem hu))
    obtain ⟨f,hf,ef⟩ := ha.multiply b
    refine ⟨_,(ha.add (Built.atom b (hs b (Finset.mem_insert_self _ _)))).sub hf,?_⟩
    rintro y ⟨u,hu,huy⟩
    rw [sub_apply,ef,add_apply]
    rcases Finset.mem_insert.mp hu with rfl|h
    · rw [huy,mul_one]
      ring
    · rw [hcov y ⟨u,h,huy⟩,one_mul,add_sub_cancel_right]

end
end TargetReconstruction.UniformOrder
