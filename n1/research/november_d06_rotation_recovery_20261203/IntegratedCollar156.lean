import Mathlib.MeasureTheory.Integral.Bochner.Set

open scoped BigOperators
namespace D06IntegratedCollar156

theorem bank_scalar_abs (p q L : ℝ) (h : 0 < p + q) :
    (p+q) * |L * ((p-q)/(p+q))| = |L| * |p-q| := by
  rw [abs_mul, abs_div, abs_of_pos h]
  field_simp

noncomputable def bankMean (p L : ι → ℝ) (s : ι ≃ ι) (z : ι) : ℝ :=
  L z * ((p z - p (s z)) / (p z + p (s z)))

theorem weighted_residual_exact {ι : Type*} [Fintype ι]
    (s : ι ≃ ι) (hs : ∀ z, s (s z) = z) (p L : ι → ℝ)
    (hp : ∀ z, 0 < p z) (hl : ∀ z, L (s z) = -L z) :
    2 * (∑ z, p z * |bankMean p L s z|) =
       ∑ z, |L z| * |p z - p (s z)| := by
  have hU (z : ι) : bankMean p L s (s z) = bankMean p L s z := by
    unfold bankMean
    rw [hl, hs]
    rw [show p (s z) - p z = -(p z - p (s z)) by ring, neg_div, neg_mul_neg, add_comm (p (s z))]
  have hsum := s.sum_comp (fun z => p z * |bankMean p L s z|)
  simp only [hU] at hsum
  calc
    _ = (∑ z, p z * |bankMean p L s z|) + (∑ z, p (s z) * |bankMean p L s z|) := by
      rw [hsum]; ring
    _ = ∑ z, (p z + p (s z)) * |bankMean p L s z| := by
      rw [← Finset.sum_add_distrib]; simp only [add_mul]
    _ = _ := Finset.sum_congr rfl (fun z _ => bank_scalar_abs _ _ _ (add_pos (hp z) (hp (s z))))

-- Positivity of a signed flip's flux is irrelevant to its symmetry: equal
-- forward/reverse joint accepted flux follows for any two conditional densities.
theorem gibbs_flux_symmetric (p q u v : ℝ) :
    min p q * u * v = min q p * v * u := by rw [min_comm q p]; ring

#print axioms bank_scalar_abs
#print axioms weighted_residual_exact
#print axioms gibbs_flux_symmetric
end D06IntegratedCollar156
