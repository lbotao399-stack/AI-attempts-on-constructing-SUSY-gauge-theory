import ReadingFit.Ratio

/-! For momenta in a punctured cube the principal Wilson denominator is positive. The support is larger than the first real Brillouin zone. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
namespace ReadingFit

def cube (M : ℕ) (p : Vector4) : Prop :=
  ∀ μ, |p μ| < 2 * π * (M:ℝ)

theorem low_positive {M : ℕ} [NeZero M] {p : Vector4} (b : cube M p) (n : p ≠ 0) :
    0 < low (scale M p) := by
  obtain ⟨μ,k⟩ := Function.ne_iff.mp n
  have x : p μ ≠ 0 := k
  have m : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  have t : |scale M p μ| < 2 * π := by
    rw [scale,abs_div,abs_of_pos m]
    exact (div_lt_iff₀ m).mpr (b μ)
  have c := off_cos (abs_pos.mpr (show scale M p μ ≠ 0 from div_ne_zero x m.ne')) t
  rw [Real.cos_abs] at c
  have v := c.trans_le (Finset.single_le_sum
    (f:=fun i => 1-cos (scale M p i)) (fun _ _ => sub_nonneg.mpr (Real.cos_le_one _))
    (Finset.mem_univ μ))
  unfold low kappa
  linarith [omega_ge (scale M p)]

theorem cube_mem (M : ℕ) [NeZero M] : {p | cube M p} ∈ 𝓝 (0:Vector4) := by
  have m : (0:ℝ) < M := by exact_mod_cast NeZero.pos M
  apply eventually_all.mpr
  intro μ
  exact (((coord 0 μ).continuousAt.abs).eventually
    (gt_mem_nhds (show |(0:Vector4) μ| < 2*π*(M:ℝ) by simp; positivity)))

end ReadingFit

#print axioms ReadingFit.low_positive
#print axioms ReadingFit.cube_mem
