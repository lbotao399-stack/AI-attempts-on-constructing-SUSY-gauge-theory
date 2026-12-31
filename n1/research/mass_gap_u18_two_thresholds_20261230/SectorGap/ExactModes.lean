import SectorGap.FinitePartTest

/-!
# Linear lifting of exact directions

Choose a linear right inverse on the image of q, then extend it
linearly to the entire label space. The remaining component is zero
precisely on the image. Neither a scalar product nor an inverse of q
on the whole space is needed.
-/

noncomputable section
open Filter Topology XuGap
namespace SectorGap
variable {V : Type} [AddCommGroup V] [Module ℂ V]

structure Splitting (q : Module.End ℂ V) where
  lift : Module.End ℂ V
  right : ∀ v, q (lift (q v)) = q v

namespace Splitting
variable {q : Module.End ℂ V}

theorem exists_lift (q : Module.End ℂ V) : Nonempty (Splitting q) := by
  obtain ⟨g,h⟩ := q.rangeRestrict.exists_rightInverse_of_surjective q.range_rangeRestrict
  obtain ⟨s,t⟩ := g.exists_extend
  refine ⟨⟨s,fun v => ?_⟩⟩
  have e : s (q v) = g (q.rangeRestrict v) := LinearMap.congr_fun t (q.rangeRestrict v)
  rw [e]
  exact congrArg Subtype.val (LinearMap.congr_fun h (q.rangeRestrict v))

variable (s : Splitting q)

def rest : Module.End ℂ V := LinearMap.id - q.comp s.lift

theorem rest_apply (v : V) : s.rest v = v - q (s.lift v) := rfl

theorem exact_zero (v : V) : s.rest (q v) = 0 := by
  rw [s.rest_apply,s.right,sub_self]

theorem ker : LinearMap.ker s.rest = LinearMap.range q := by
  ext v
  rw [LinearMap.mem_ker]
  refine ⟨fun h => ⟨s.lift v,?_⟩,?_⟩
  · rw [s.rest_apply,sub_eq_zero] at h
    exact h.symm
  · rintro ⟨w,rfl⟩
    exact s.exact_zero _

end Splitting

namespace Modes
variable (A B : Modes V)

/-- The second block carries the negative labels, leaving the scalar
functions of both expansions unchanged. -/
def diff : Modes V :=
  ⟨A.n + B.n,Fin.append A.c B.c,Fin.append A.v (fun j => -B.v j)⟩

theorem diff_sample (t : ℝ) :
    (A.diff B).sample t = A.sample t - B.sample t := by
  simp only [sample,diff,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

theorem diff_part (L : FinitePart) :
    (A.diff B).part L = A.part L - B.part L := by
  simp only [part,diff,Fin.sum_univ_add,Fin.append_left,Fin.append_right,
    smul_neg,Finset.sum_neg_distrib,sub_eq_add_neg]

def support : Submodule ℂ V := Submodule.span ℂ (Set.range A.v)

theorem part_mem (L : FinitePart) : A.part L ∈ A.support := by
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (show A.v j ∈ Set.range A.v from ⟨j,rfl⟩))

theorem test_size (A : Modes V) {I : Type} (P : Separated I V) :
    ∃ K : Finset I, K.card ≤ A.n ∧ Reads P A.support K := by
  letI : FiniteDimensional ℂ A.support :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  obtain ⟨K,hk,h⟩ := finite_readings P A.support
  exact ⟨K,hk.trans (by simpa using finrank_range_le_card (R := ℂ) A.v),h⟩

end Modes
end SectorGap

#print axioms SectorGap.Splitting.exists_lift
#print axioms SectorGap.Splitting.rest_apply
#print axioms SectorGap.Splitting.exact_zero
#print axioms SectorGap.Splitting.ker
#print axioms SectorGap.Modes.diff_sample
#print axioms SectorGap.Modes.diff_part
#print axioms SectorGap.Modes.part_mem
#print axioms SectorGap.Modes.test_size
