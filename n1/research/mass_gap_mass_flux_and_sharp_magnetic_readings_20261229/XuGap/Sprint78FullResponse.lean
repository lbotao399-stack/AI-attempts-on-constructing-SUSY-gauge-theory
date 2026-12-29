import XuGap.Sprint78OriginalGrid

/-!
# The part of the neutral response missed by all six preferred tests
-/
noncomputable section
namespace XuGap.Sprint78
open scoped InnerProductSpace ComplexConjugate
open Submodule Module XuGap.Sprint26 XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Op Config)
variable {n K : ℕ} {U : Config n} {B ε t : ℝ}

open XuGap.NativePTransitions947 (Vec)
open XuGap.MagneticGroundCover947 XuGap.MagneticGroundNull947 XuGap.MagneticGroundFrameActual947
open XuGap.NativeMagneticNeutralLift947 (perturbPhi)

/-- The unused colour has the same spin as the positive reader. -/
def unused (x : Vec) : Fiber :=
  tint lowerColor (spin0Embed (conj (perturbPhi (reflected x))))

theorem split_vertex (x : Vec) :
    neutralResponse 1 x = preferred (readingColumn 1) x - unused x := by
  have a : preferred (readingColumn 1) x =
      tint upper (spin0Embed (perturbPhi (reflected x))) := rfl
  rw [a, neutralResponse, shiftedColor, unused]
  congr 2 <;> apply PiLp.ext <;> intro i <;> fin_cases i <;>
    simp [otherAxis, MagneticGrid.unitSpin, MagneticSpin947.gamma, MagneticSpin947.g1, spin0Embed]

theorem unused_vertex (j : Preferred) (x : Vec) :
    ⟪unused x, preferred j x⟫_ℂ = 0 := by
  rcases j with r|r|i
  · rw [unused, preferred, positiveColumn, colored, tint_inner, lowerColor, upper, color_isometry]
    simp
  · rw [unused, preferred, negativeColumn, colored, tint_inner]
    simp [negativeGroundCover, positiveGroundCover, MagneticSpin947.spinJ, spin0Embed,
      PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_four]
  · rw [unused, preferred, neutralColumn, colored, tint_inner, lowerColor, neutral_inner]
    simp

theorem equal_vertex (x : Vec) :
    ⟪unused x, unused x⟫_ℂ =
      ⟪preferred (readingColumn 1) x, preferred (readingColumn 1) x⟫_ℂ := by
  have a : preferred (readingColumn 1) x =
      tint upper (spin0Embed (perturbPhi (reflected x))) := rfl
  rw [a, unused, tint_inner, tint_inner, positive_normal, negative_normal]
  simp [spin0Embed, PiLp.inner_apply, RCLike.inner_apply', Fin.sum_univ_four, mul_comm]

theorem response_parts (n : ℕ) :
    sample n (neutralResponse 1) = reader n 1 - sample n unused ∧
    sample n unused ∈ (trialPlus n)ᗮ ∧ ‖sample n unused‖ = ‖reader n 1‖ := by
  refine ⟨?_,?_,?_⟩
  · apply PiLp.ext
    intro x
    change (n:ℝ)⁻¹^2 • neutralResponse 1 (vertex x) =
      (n:ℝ)⁻¹^2 • preferred (readingColumn 1) (vertex x) - (n:ℝ)⁻¹^2 • unused (vertex x)
    rw [split_vertex, smul_sub]
  · apply ((trialPlus n).mem_orthogonal' _).mpr
    intro w hw
    obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ).mp hw
    rw [← hc, inner_sum]
    apply Finset.sum_eq_zero
    intro j _
    rw [inner_smul_right, corner_gram]
    simp only [unused_vertex, smul_zero, Finset.sum_const_zero, mul_zero]
  · have h : ⟪sample n unused,sample n unused⟫_ℂ = ⟪reader n 1,reader n 1⟫_ℂ := by
      rw [reader, corner_gram, corner_gram]
      simp_rw [equal_vertex]
    have a := congrArg norm h
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, norm_pow, norm_pow,
      RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (norm_nonneg _)] at a
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp a

theorem response_projection (n : ℕ) :
    pr (trialPlus n) (sample n (neutralResponse 1)) = reader n 1 ∧
    ‖sample n (neutralResponse 1)‖ = Real.sqrt 2 * ‖reader n 1‖ := by
  obtain ⟨a,b,c⟩ := response_parts n
  rw [a]
  constructor
  · rw [map_sub, pr_self (reader_in n 1), pr_zero.mpr b, sub_zero]
  · apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [sub_eq_add_neg, orthogonal_sum_sq _ (reader_in n 1) ((trialPlus n)ᗮ.neg_mem b),
      norm_neg, c, mul_pow, Real.sq_sqrt (by norm_num)]
    ring

end XuGap.Sprint78
end

#print axioms XuGap.Sprint78.unused
#print axioms XuGap.Sprint78.split_vertex
#print axioms XuGap.Sprint78.unused_vertex
#print axioms XuGap.Sprint78.equal_vertex
#print axioms XuGap.Sprint78.response_parts
#print axioms XuGap.Sprint78.response_projection
