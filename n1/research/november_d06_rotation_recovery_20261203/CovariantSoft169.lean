import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace D06CovariantSoft169

theorem soft_crossing {f : ℝ → ℝ} {η : ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1))
    (hη : 0 < η) (hη1 : η ≤ 1)
    (h0 : 3 ≤ f 0) (h1 : f 1 < 0) :
    ∃ t ∈ Set.Ioo 0 1, f t = η / 2 := by
  have hm : η / 2 ∈ Set.Icc (f 1) (f 0) := ⟨by linarith, by linarith⟩
  obtain ⟨t, ht, he⟩ := (Set.mem_image _ _ _).mp
    (intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hf hm)
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 ?_, lt_of_le_of_ne ht.2 ?_⟩, he⟩
  · intro hh
    subst t
    linarith
  · intro hh
    subst t
    linarith

/-- Scalar estimate after projecting the eigen-equation away from the defect.
The geometric and Hessian realization of these hypotheses is not formalized. -/
theorem step_two_modulus {s p t lam ε : ℝ}
    (hs : 0 ≤ s) (hp : 0 ≤ p) (htp : t ≤ p)
    (hn : s ^ 2 + p ^ 2 = 1) (hlam : lam ≤ 1)
    (hε : ε ≤ 1 / 8) (hproj : (4 - lam) * p ≤ ε) :
    (s - t) ^ 2 ≥ 1 / 4 := by
  have h3 : 3 * p ≤ ε := by nlinarith [mul_nonneg (sub_nonneg.mpr hlam) hp]
  have hp' : p ≤ 1 / 24 := by linarith
  have hs' : 3 / 4 ≤ s := by
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.le) (show 0 ≤ 3 / 4 + s by linarith),
      mul_nonneg (sub_nonneg.mpr hp') (show 0 ≤ 1 / 24 + p by linarith)]
  have hgap : 1 / 2 ≤ s - t := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hgap) (show 0 ≤ s - t + 1 / 2 by linarith)]

#print axioms soft_crossing
#print axioms step_two_modulus

end D06CovariantSoft169
