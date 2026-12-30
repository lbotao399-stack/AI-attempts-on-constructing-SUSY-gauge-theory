import SchwartzGramContinuity
import ActualWordFlow

/-! The actual Step17 translation law on the full canonical joint hierarchy
implies the two scalar OS translation identities. Reflection changes only
the normal displacement sign. No assumed time balance or transverse Gram
invariance is needed independently of the source translation law. -/
noncomputable section
open scoped Topology SchwartzMap BigOperators NNReal
namespace Step18.Canonical

theorem reflectPoint_sub_flip (axis : Fin 4) (u : ℝ) (x v : Paper.Space) :
    reflectPoint axis u x - v = reflectPoint axis u (x - flip axis v) := by
  ext μ
  by_cases h : μ = axis <;> simp [reflectPoint, flip, h] <;> ring

theorem reflectedTest_translate {k : ℕ} (axis : Fin 4) (u : ℝ)
    (v : Paper.Space) (f : JointTest k) :
    reflectedTest axis u (translateTest v f) =
      translateTest (flip axis v) (reflectedTest axis u f) := by
  ext x
  simp only [reflectedTest_apply, translateTest_apply]
  congr 2
  funext j
  exact reflectPoint_sub_flip axis u (x j.rev) v

/-- The concrete tensor intertwines common physical translation of both
profiles, retaining all joint source positions. -/
theorem schwartzTensor_translate {k l : ℕ} (v : Paper.Space)
    (f : JointTest k) (g : JointTest l) :
    schwartzTensor (translateTest v f) (translateTest v g) =
      translateTest v (schwartzTensor f g) := by
  ext x
  simp only [schwartzTensor_apply, translateTest_apply]

/-- The actual hierarchy's translation law (Step17), not a property of
a freely chosen Hilbert kernel. -/
def HierarchyTranslationInvariant (S : Hierarchy) : Prop :=
  ∀ k labels (f : JointTest k) v, S k labels (translateTest v f) = S k labels f

theorem sourceGram_translate_relative (S : Hierarchy) (R : LabelReflection)
    (axis : Fin 4) (u : ℝ) (hS : HierarchyTranslationInvariant S)
    (w v : Word) (a b : Paper.Space) :
    sourceGram S actualJointTensor R axis u (w.translate a) (v.translate b) =
      sourceGram S actualJointTensor R axis u w (v.translate (b - flip axis a)) := by
  unfold sourceGram Word.translate
  apply Finset.sum_congr rfl
  intro m hm
  change reflectionCoeff R axis w m *
    S (w.length+v.length) _ (schwartzTensor (reflectedTest axis u (translateTest a w.test))
      (translateTest b v.test)) =
    reflectionCoeff R axis w m *
    S (w.length+v.length) _ (schwartzTensor (reflectedTest axis u w.test)
      (translateTest (b-flip axis a) v.test))
  rw [reflectedTest_translate]
  have he : translateTest b v.test =
      translateTest (flip axis a) (translateTest (b-flip axis a) v.test) := by
    rw [translateTest_add]
    congr 1
    abel
  rw [he, schwartzTensor_translate, hS]

#print axioms reflectPoint_sub_flip
#print axioms reflectedTest_translate
#print axioms schwartzTensor_translate
#print axioms sourceGram_translate_relative
end Step18.Canonical

namespace Step19Prep.Actual
open Step18.Canonical

theorem flip_timeVector (axis : Fin 4) (s : ℝ≥0) :
    flip axis (timeVector axis s) = -timeVector axis s := by
  ext μ
  by_cases h : μ = axis <;> simp [timeVector, normalShift, Step18.Canonical.flip, h]

theorem flip_transverse (axis : Fin 4) (v : transverse axis) :
    flip axis (v : Paper.Space) = v := by
  ext μ
  by_cases h : μ = axis
  · subst μ
    simp [Step18.Canonical.flip, show (v : Paper.Space) axis = 0 from v.property]
  · simp [Step18.Canonical.flip, h]

/-- Positive normal translation balance follows from actual hierarchy
translation invariance and the reflected time sign. -/
theorem source_time_balance (S : Hierarchy) (R : LabelReflection) (axis : Fin 4)
    (u : ℝ) (hS : HierarchyTranslationInvariant S) (s t : ℝ≥0)
    (w v : HalfWord axis u) :
    halfGram S actualJointTensor R axis u (timeShift s w) (timeShift t v) =
      halfGram S actualJointTensor R axis u w (timeShift (s+t) v) := by
  change sourceGram S actualJointTensor R axis u (w.val.translate (timeVector axis s))
    (v.val.translate (timeVector axis t)) = sourceGram S actualJointTensor R axis u
      w.val (v.val.translate (timeVector axis (s+t)))
  rw [sourceGram_translate_relative S R axis u hS, flip_timeVector, sub_neg_eq_add,
    timeVector_add, add_comm (timeVector axis t) (timeVector axis s)]

/-- Transverse translation invariance, with no operator assumption. -/
theorem source_space_invariance (S : Hierarchy) (R : LabelReflection) (axis : Fin 4)
    (u : ℝ) (hS : HierarchyTranslationInvariant S) (z : transverse axis)
    (w v : HalfWord axis u) :
    halfGram S actualJointTensor R axis u (spaceShift z w) (spaceShift z v) =
      halfGram S actualJointTensor R axis u w v := by
  change sourceGram S actualJointTensor R axis u (w.val.translate z)
    (v.val.translate z) = sourceGram S actualJointTensor R axis u w.val v.val
  rw [sourceGram_translate_relative S R axis u hS, flip_transverse, sub_self]
  have hv : v.val.translate 0 = v.val := by
    cases v.val
    simp [Word.translate]
  rw [hv]

#print axioms flip_timeVector
#print axioms flip_transverse
#print axioms source_time_balance
#print axioms source_space_invariance
end Step19Prep.Actual
