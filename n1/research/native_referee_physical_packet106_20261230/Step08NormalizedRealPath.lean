import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith

namespace Paper
open Complex

/-- Cancellation of one fixed orientation scalar in the normalized Pfaffian. -/
theorem normalized_orientation_ratio_real (a b d : ℂ)
    (hb : b ≠ 0) (ha : star a = d*a) (hs : star b = d*b) :
    star (a/b) = a/b := by
  have hd : d ≠ 0 := by
    intro h
    rw [h, zero_mul] at hs
    exact hb (by simpa using congrArg star hs)
  rw [star_div₀, ha, hs]
  exact mul_div_mul_left _ _ hd

/-- The actual Gaussian normalized branch has no sign change on its real path.
The Pfaffian conjugation and the nonnormal exponential path provide hreal and hne. -/
theorem normalized_real_path_positive (f : ℝ → ℂ)
    (h : ContinuousOn f (Set.Icc 0 1))
    (h0 : f 0 = 1)
    (hreal : ∀ t ∈ Set.Icc (0:ℝ) 1, star (f t) = f t)
    (hne : ∀ t ∈ Set.Icc (0:ℝ) 1, f t ≠ 0) :
    ∀ t ∈ Set.Icc (0:ℝ) 1, 0 < (f t).re := by
  have hz : ∀ t ∈ Set.Icc (0:ℝ) 1, (f t).re ≠ 0 := by
    intro t ht he
    have hi : (f t).im = 0 := by
      have e := congrArg Complex.im (hreal t ht)
      simp at e
      linarith
    apply hne t ht
    apply Complex.ext <;> simp [he, hi]
  have hc : ContinuousOn (fun t => (f t).re) (Set.Icc 0 1) :=
    Complex.continuous_re.comp_continuousOn h
  intro t ht
  by_contra! hneg
  have hm : (0:ℝ) ∈ Set.Icc ((f t).re) ((f 0).re) := by
    simp [h0, hneg]
  obtain ⟨u,hu,hfu⟩ := intermediate_value_Icc' (a:=0) (b:=t) ht.1
    (hc.mono (Set.Icc_subset_Icc le_rfl ht.2)) hm
  exact hz u ⟨hu.1,hu.2.trans ht.2⟩ hfu

end Paper
#print axioms Paper.normalized_orientation_ratio_real
#print axioms Paper.normalized_real_path_positive
