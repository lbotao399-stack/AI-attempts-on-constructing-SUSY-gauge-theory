import KernelJets.Reserve
import GroupedPaths.LengthMoments

/-! The moving density and polynomial losses use only part of the reserved decay. The comparison integral has half the original real precision. -/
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

theorem density_norm (Q : Matrix ι ι ℝ) (β : ℂ) (z : ι → ℝ) :
    ‖originalJoinedDensity944 Q β z‖ =
      ‖originalComplexPartition944 Q β‖⁻¹ * Real.exp (-β.re*originalRealQuadratic944 Q z/2) := by
  rw [originalJoinedDensity944,norm_div,Complex.norm_exp,div_eq_inv_mul]
  simp

include data in
theorem spare (z : ι → ℝ) :
    -β.re*originalRealQuadratic944 Q z/2 +
      (2*(∑ g, x g) + 1/(16*Kc) * (∑ i, (z i)^2)) +
      2/(16*Kc)*energy z ≤
      (2*(∑ g, x g) + 2/(16*Kc)) + -originalRealQuadratic944 ((β.re/2) • Q) z/2 := by
  have h := floor data z
  have s : 0 ≤ Kc⁻¹ * ∑ i, (z i)^2 := by
    have p := data.pos
    positivity
  have eq : originalRealQuadratic944 ((β.re/2) • Q) z =
      β.re/2 * originalRealQuadratic944 Q z := by
    rw [originalRealQuadratic944,smul_mulVec,dotProduct_smul,smul_eq_mul]
    rfl
  rw [eq,energy,show 1/(16*Kc) = Kc⁻¹/16 by ring,show 2/(16*Kc) = Kc⁻¹/8 by ring]
  linarith

include data in
theorem compare (N : ℕ) (z : ι → ℝ) :
    ‖originalJoinedDensity944 Q β z‖ * (∏ g, ratioPrice d x g z) *
      (energy z^N * Real.exp (1/(16*Kc)*energy z)) ≤
      (‖originalComplexPartition944 Q β‖⁻¹ * (∏ g, x g) *
        ((N.factorial:ℝ)/(2/(16*Kc)-1/(16*Kc))^N) * Real.exp (2*(∑ g, x g)+2/(16*Kc))) *
         Real.exp (-originalRealQuadratic944 ((β.re/2) • Q) z/2) := by
  have p := data.pos
  have lt : 1/(16*Kc) < 2/(16*Kc) := by gcongr; norm_num
  have xp : 0 ≤ ∏ g, x g := Finset.prod_nonneg fun i _ => data.price i
  have de := sub_pos.mpr lt
  have se := energy_pos z
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (ratio_product data z) (norm_nonneg _))
    (length_moment lt se.le N) (by positivity) (by positivity)).trans ?_
  rw [density_norm]
  have e := Real.exp_le_exp.mpr (spare data z)
  rw [Real.exp_add,Real.exp_add,Real.exp_add (2*(∑ g, x g)+2/(16*Kc))] at e
  convert! mul_le_mul_of_nonneg_left e
    (show 0 ≤ ‖originalComplexPartition944 Q β‖⁻¹ * (∏ g, x g) *
      ((N.factorial:ℝ)/(2/(16*Kc)-1/(16*Kc))^N) by positivity) using 1 <;> ring

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.density_norm
#print axioms XuGap.KernelJets.spare
#print axioms XuGap.KernelJets.compare
