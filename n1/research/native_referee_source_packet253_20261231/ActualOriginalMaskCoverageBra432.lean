import Mathlib.Tactic
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Data.Complex.Basic
noncomputable section
namespace ActualOriginalPair
variable {S : Type*} [DecidableEq S]
abbrev Mask (S : Type*) [DecidableEq S] :=
  {m : Finset S × Finset S // m.2 ⊆ m.1}
def addMask (X J : Finset S) (hJ : J ⊆ X) (m : Mask S) : Mask S :=
  ⟨(m.val.1 ∪ X,m.val.2 ∪ J),Finset.union_subset_union m.property hJ⟩
theorem addMask_inj {X J : Finset S} (hJ : J ⊆ X)
    {m n : Mask S} (hm : Disjoint m.val.1 X) (hn : Disjoint n.val.1 X)
    (h : addMask X J hJ m = addMask X J hJ n) : m = n := by
  apply Subtype.ext
  apply Prod.ext
  · have h' : m.val.1 ∪ X = n.val.1 ∪ X := congrArg (fun k : Mask S => k.val.1) h
    ext a
    by_cases ha : a ∈ X
    · have hm' : a ∉ m.val.1 := fun hh => Finset.disjoint_left.mp hm hh ha
      have hn' : a ∉ n.val.1 := fun hh => Finset.disjoint_left.mp hn hh ha
      simp only [hm',hn']
    · have eq := congrArg (fun R : Finset S => a ∈ R) h'
      simpa only [Finset.mem_union,ha,or_false] using Iff.of_eq eq
  · have h' : m.val.2 ∪ J = n.val.2 ∪ J := congrArg (fun k : Mask S => k.val.2) h
    ext a
    by_cases ha : a ∈ J
    · have hm' : a ∉ m.val.2 := fun hh =>
        Finset.disjoint_left.mp hm (m.property hh) (hJ ha)
      have hn' : a ∉ n.val.2 := fun hh =>
        Finset.disjoint_left.mp hn (n.property hh) (hJ ha)
      simp only [hm',hn']
    · have eq := congrArg (fun R : Finset S => a ∈ R) h'
      simpa only [Finset.mem_union,ha,or_false] using Iff.of_eq eq


open scoped BigOperators
abbrev State (S : Type*) [DecidableEq S] (E : Type*) := Mask S → E

variable {E : Type*} [Fintype S]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
abbrev Covers (D : Finset S) := {B : Finset S // D ⊆ B}
def coverMask (D : Finset S) (B : Covers D) : Mask S := ⟨(B.val,D),B.property⟩
theorem coverMask_flag (D : Finset S) (B : Covers D) : (coverMask D B).val.2 = D := rfl
theorem coverMask_inj (D : Finset S) : Function.Injective (coverMask D) := by
  intro B C h
  apply Subtype.ext
  exact congrArg (fun m : Mask S => m.val.1) h
theorem coverMask_complete (D : Finset S) (m : Mask S) (h : m.val.2 = D) :
    ∃! B : Covers D, coverMask D B = m := by
  have hsub : D ⊆ m.val.1 := by rw [←h]; exact m.property
  let B : Covers D := ⟨m.val.1,hsub⟩
  have he : coverMask D B = m := by
    apply Subtype.ext
    exact Prod.ext rfl h.symm
  exact ⟨B,he,fun C hC => coverMask_inj D (hC.trans he.symm)⟩
noncomputable def finalCoverageBra (D : Finset S) (V : E→L[ℂ]ℂ) : State S E→L[ℂ]ℂ := by
  classical
  exact ∑ B : Covers D, V.comp (ContinuousLinearMap.proj (coverMask D B))
theorem finalCoverageBra_apply (D : Finset S) (V : E→L[ℂ]ℂ) (v : State S E) :
    finalCoverageBra D V v = ∑ B : Covers D, V (v (coverMask D B)) := by
  classical
  simp [finalCoverageBra,ContinuousLinearMap.comp_apply]
theorem finalCoverageBra_norm (D : Finset S) (V : E→L[ℂ]ℂ) :
    ‖finalCoverageBra D V‖ ≤ (Fintype.card (Covers D) : ℝ) * ‖V‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [finalCoverageBra_apply]
  calc
    ‖∑ B : Covers D, V (v (coverMask D B))‖ ≤
        ∑ B : Covers D, ‖V (v (coverMask D B))‖ := norm_sum_le _ _
    _ ≤ ∑ B : Covers D, ‖V‖ * ‖v‖ := Finset.sum_le_sum fun B _ =>
      (V.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm v _) (norm_nonneg _))
    _ = (Fintype.card (Covers D) : ℝ) * ‖V‖ * ‖v‖ := by simp [mul_assoc]
theorem coverCard_bound (D : Finset S) : Fintype.card (Covers D) ≤ Fintype.card (Finset S) :=
  Fintype.card_le_of_injective Subtype.val Subtype.val_injective
theorem finalCoverageBra_uniform (D : Finset S) (V : E→L[ℂ]ℂ) :
    ‖finalCoverageBra D V‖ ≤ (Fintype.card (Finset S) : ℝ) * ‖V‖ :=
  (finalCoverageBra_norm D V).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast coverCard_bound D) (norm_nonneg _))


end ActualOriginalPair
end
#print axioms ActualOriginalPair.coverMask_complete
#print axioms ActualOriginalPair.finalCoverageBra_uniform
