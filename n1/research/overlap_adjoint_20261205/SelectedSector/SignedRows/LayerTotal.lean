import SignedRows.ScaledLayers

/-! The same nonnegative price works at all fields, with an independent choice of field for every class vector and output. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualWickTablePolynomial851
variable {Ω Y : Type} [Fintype Y] [LinearOrder Y] {n : ℕ} {α s b h : ℝ}
  (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))
  (x : Ω) (τ : Fin n → ℕ)

theorem price_summable (hh : 0 < h) :
    Summable (fun u : (Fin n → ℕ) × Finset Y => layerPrice A u.1 b h u.2) := by
  let f := fun y : Finset Y => h^y.card * basisPrice A.price b y / h^n
  have t : 0 ≤ f := fun y => div_nonneg (mul_nonneg (pow_nonneg hh.le _) (basisPrice_nn A.nonneg b y))
      (pow_nonneg hh.le _)
  exact (decay_budget n).1.mul_of_nonneg (hasSum_fintype f).summable (fun u => (decay_pos u).le) t

theorem price_total (hh : 0 < h) (o : ∀ i, ∑ y, A.price i y ≤ s) :
    (∑' u : (Fin n → ℕ) × Finset Y, layerPrice A u.1 b h u.2) ≤
      ((1-Real.exp (-(1:ℝ)/4))⁻¹ * (Real.sqrt (1+b^2)*(1+h*s)) / h)^n := by
  rw [(price_summable A (b := b) hh).tsum_prod]
  simp only [layerPrice, tsum_fintype, ← Finset.mul_sum, ← Finset.sum_div, tsum_mul_right]
  rw [div_pow, mul_pow, mul_div_assoc]
  have a := basisPrice_total A.nonneg hh.le o b
  rw [Fintype.card_fin] at a
  refine mul_le_mul (decay_budget n).2 (div_le_div_of_nonneg_right a (pow_nonneg hh.le _))
    (div_nonneg (Finset.sum_nonneg (fun y _ => mul_nonneg (pow_nonneg hh.le _)
      (basisPrice_nn A.nonneg b y))) (pow_nonneg hh.le _)) ?_
  exact (tsum_nonneg (fun u : Fin n → ℕ => (decay_pos u).le)).trans (decay_budget n).2

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.price_summable
#print axioms XuGap.SignedRows.price_total
