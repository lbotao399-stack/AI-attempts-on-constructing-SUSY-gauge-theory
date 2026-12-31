import TargetReconstruction.Rotation.StepBalance
import TargetReconstruction.Rotation.StepPositive

/-! # Decay of the stress pair from the degree-three approximation -/

namespace TargetReconstruction.Rotation
open Filter Paper
open Step
noncomputable section

variable {K : Tensor} {q : ℕ}

private lemma mixedTime (h : StressPair K) (ap : Approx K q) (hq : 1 ≤ q)
    {b : I4} (hb : 3 ≠ b) : Small q (S K 3 b 3) := by
  apply shear h ap hq hb
  obtain ⟨M,hm,m⟩ := diagonal h ap hq 3 3
  obtain ⟨N,hn,n⟩ := diagonal h ap hq b 3
  refine ⟨M+N,by positivity,?_⟩
  filter_upwards [m,n,eventually_gt_atTop 0] with t u v ht
  rw [add_div]
  exact (cross h 3 b ht).trans (add_le_add u v)

private lemma entry (h : StressPair K) (ap : Approx K q) (hq : 1 ≤ q)
    (a b : I4) : Small q (S K a b 3) := by
  by_cases ab : a = b
  · subst b
    exact diagonal h ap hq a 3
  by_cases ha : a = 3
  · subst a
    exact mixedTime h ap hq ab
  by_cases hb : b = 3
  · subst b
    obtain ⟨M,hm,m⟩ := mixedTime h ap hq (Ne.symm ha)
    refine ⟨M,hm,?_⟩
    filter_upwards [m,eventually_gt_atTop 0] with t u ht
    unfold S A slice
    rw [h.symm _ _ _ _ _ (axis_ne 3 ht),h.symm' _ _ _ _ _ (axis_ne 3 ht)]
    exact u
  apply spatial h ap hq (Ne.symm hb) (Ne.symm ha) (Ne.symm ab)
    (mixedTime h ap hq (Ne.symm hb))
  intro x y hx hy
  simpa [tensorSign,ha,hb,S] using positive h a b x y hx hy

private lemma uniform (h : StressPair K) (ap : Approx K q) (hq : 1 ≤ q)
    (a b : I4) : ∃ M : ℝ, ∀ t : ℝ, 1 ≤ t → ‖S K a b 3 t‖ ≤ M / t^q := by
  obtain ⟨M,_,m⟩ := entry h ap hq a b
  obtain ⟨r,hr⟩ := eventually_atTop.1 m
  have sign : ‖tensorSign a b‖ = 1 := by
    unfold tensorSign
    split_ifs <;> simp
  let B := ‖S K a b 3 1‖
  refine ⟨max M (B*r^q), fun t ht => ?_⟩
  have pt : 0 < t := by linarith
  rcases le_total r t with rt|tr
  · exact (hr t rt).trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))
  have z := (positive h a b 1 t one_pos ht).trans (Complex.re_le_norm _)
  rw [norm_mul,sign,one_mul,norm_mul,sign,one_mul] at z
  apply (le_div_iff₀ (by positivity : 0 < t^q)).2
  exact (mul_le_mul z (pow_le_pow_left₀ pt.le tr q) (by positivity) (norm_nonneg _)).trans
    (le_max_right _ _)

theorem quadStep : QuadStep := by
  intro K h q hq ap
  choose M hm using uniform h ap hq
  obtain ⟨C,hC⟩ := Finite.exists_le (fun p : I4 × I4 => M p.1 p.2)
  refine ⟨C,fun i j t ht => ?_⟩
  have pt : 0 < t := by linarith
  exact (hm i j t ht).trans (div_le_div_of_nonneg_right (hC (i,j)) (by positivity))

end
end TargetReconstruction.Rotation

