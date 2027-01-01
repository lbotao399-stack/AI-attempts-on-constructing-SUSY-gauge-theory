import TargetMassCoefficients.Radial

/-! Exact cost of retaining any finite list of orders, including the vacuum. -/

namespace TargetMassCoefficients
open Polynomial MeasureTheory Filter Paper
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
noncomputable section

theorem roster (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) {r : ℝ} (hr : 0 ≤ r)
    (s : Finset ℕ) : ∑ j ∈ s, ‖p.coeff j‖ * r ^ j ≤ ‖p.eval (r : ℂ)‖ := by
  let t := Finset.range (p.natDegree + 1)
  have sub : s ∩ t ⊆ t := Finset.inter_subset_right
  rw [total p h hr]
  refine le_trans (le_of_eq (Finset.sum_subset (Finset.inter_subset_left (s₁ := s)
    (s₂ := t)) ?_).symm) (Finset.sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro j hj hn
    have hu : j ∉ t := fun e => hn (Finset.mem_inter.mpr ⟨hj, e⟩)
    have hv : p.natDegree < j := Nat.lt_of_succ_le
      (Nat.le_of_not_gt (fun w => hu (Finset.mem_range.mpr w)))
    rw [coeff_eq_zero_of_natDegree_lt hv, norm_zero, zero_mul]
  · exact fun j _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr j)

theorem single (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) (h0 : p.coeff 0 = 1)
    {r : ℝ} (hr : 0 ≤ r) {j : ℕ} (hj : 0 < j) :
    1 + ‖p.coeff j‖ * r ^ j ≤ ‖p.eval (r : ℂ)‖ := by
  simpa [hj.ne, Ne.symm hj.ne, h0] using roster p h hr {0, j}

theorem forward (p : ℂ[X]) (h : ∀ j, 0 ≤ p.coeff j) (h0 : p.coeff 0 = 1)
    {r : ℝ} (hr : 0 < r) {j : ℕ} (hj : 0 < j) :
    ‖p.coeff j‖ ≤ (‖p.eval (r : ℂ)‖ - 1) / r ^ j := by
  exact (le_div_iff₀ (pow_pos hr j)).mpr
    (le_sub_iff_add_le'.mpr (single p h h0 hr.le hj))

end
end TargetMassCoefficients

#print axioms TargetMassCoefficients.roster
#print axioms TargetMassCoefficients.single
#print axioms TargetMassCoefficients.forward
