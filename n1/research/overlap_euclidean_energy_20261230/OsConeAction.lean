import OsConeCompact
import OsConeWord

/-!
# Invariant algebraic spans and eventual inclusion of every positive word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {L : Type} {R : Alphabet L} {M : Motion R} {S : Space (Word R)}
variable {c : ℝ}

theorem cone_stable {P U} (r : Represents M S P U) (c : ℝ) (s : ℝ≥0) :
    ∀ v ∈ coneSpace S c, P s v ∈ coneSpace S c := by
  letI := S.normed
  letI := S.inner
  intro v hv
  unfold coneSpace at hv
  induction hv using Submodule.span_induction with
  | mem v a =>
    obtain ⟨w,k,rfl⟩ := a
    rw [heat_later r]
    exact Submodule.subset_span ⟨later M s w,in_cone_later M w s
      (fun a m x y => lt_of_lt_of_le (k a m x y) (le_add_of_nonneg_left s.property)),rfl⟩
  | zero => rw [map_zero];exact (coneSpace S c).zero_mem
  | add _ _ _ _ a b => rw [map_add];exact (coneSpace S c).add_mem a b
  | smul t _ _ a => rw [map_smul];exact (coneSpace S c).smul_mem t a

theorem cone_eventual {P U} (r : Represents M S P U) (c : ℝ) (w : Word R) :
    ∃ n : ℕ, P n (vector S w) ∈ coneSpace S c := by
  letI := S.normed
  letI := S.inner
  obtain ⟨n,b⟩ := eventually_cone w c
  refine ⟨n,?_⟩
  rw [heat_later r]
  refine Submodule.subset_span ⟨later M n w,in_cone_later M w n ?_,rfl⟩
  simpa only [NNReal.coe_natCast] using b

#print axioms OsReflection.cone_stable
#print axioms OsReflection.cone_eventual
end OsReflection
