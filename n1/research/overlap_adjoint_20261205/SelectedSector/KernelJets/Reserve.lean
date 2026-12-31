import KernelJets.Position
import GroupedPaths.GaussianOutputs

/-! The original precision floor and the ordered ratio smallness leave a strictly positive fraction of Gaussian decay in every unbounded position. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open GroupedPaths MagneticGrid Matrix Filter Topology MeasureTheory
open scoped ENNReal ContDiff
variable {γ ι κ χ : Type} [Fintype γ] [Fintype ι] [DecidableEq ι]
    [Fintype χ] {chart : Set (ι → ℝ)}
    {β : ℂ} {Kc Dc a R S : ℝ} {k : ℕ} {e : κ × χ ↪ ι}
    {Q C : Matrix ι ι ℝ} {d : γ → ι → ℝ} {x : γ → ℝ}
    {ratio : γ → (ι → ℝ) → ℂ} {mark : (ι → ℝ) → ℂ}
    (data : GaussianData Q C β Kc Dc a R S k e d x ratio mark chart)

include data in
theorem floor (z : ι → ℝ) :
    Kc⁻¹*(∑ i, (z i)^2) ≤ β.re * originalRealQuadratic944 Q z := by
  have h := (originalCovariancePrecisionFloor944 C (β.re • Q) data.pos
    (originalPositiveCovarianceScale944 data.positive data.realPart) data.inverse data.cap
    ).dotProduct_mulVec_nonneg z
  rw [sub_mulVec,dotProduct_sub,smul_mulVec,smul_mulVec,one_mulVec,dotProduct_smul,
    dotProduct_smul,smul_eq_mul,smul_eq_mul,sub_nonneg] at h
  simpa only [originalRealQuadratic944,dotProduct,Pi.star_apply,star_trivial,sq] using h

include data in
theorem ratio_sum (z : ι → ℝ) :
    (∑ g, 2*x g*(1 + ∑ i, d g i*(z i)^2)) ≤
      2*(∑ g, x g) + 1/(16*Kc) * (∑ i, (z i)^2) := by
  simp only [mul_add,mul_one,Finset.mul_sum,Finset.sum_add_distrib]
  apply add_le_add le_rfl
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have h : 2*(∑ g, d g i*x g) ≤ 1/(16*Kc) := by
    have p := data.small i
    rw [show 1/(16*Kc) = 1/(2*Kc)/8 by ring]
    linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (sq_nonneg (z i)))
  rw [Finset.mul_sum,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

include data in
theorem ratio_product (z : ι → ℝ) :
    (∏ g, ratioPrice d x g z) ≤
      (∏ g, x g) * Real.exp (2*(∑ g, x g) + 1/(16*Kc) * (∑ i, (z i)^2)) := by
  unfold ratioPrice
  rw [Finset.prod_mul_distrib,← Real.exp_sum]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ratio_sum data z))
    (Finset.prod_nonneg fun g _ => data.price g)

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.floor
#print axioms XuGap.KernelJets.ratio_sum
#print axioms XuGap.KernelJets.ratio_product
