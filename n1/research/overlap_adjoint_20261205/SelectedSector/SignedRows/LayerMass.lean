import SignedRows.LayerGeometric
import SignedRows.LayerTable

/-! The fourth-length weight stays on each vector of occurrence classes, including the empty vector. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualWickTablePolynomial851
variable {Ω Y : Type} [Fintype Y] [LinearOrder Y] {n : ℕ} {α s b h : ℝ}
  (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))
  (x : Ω) (τ : Fin n → ℕ)

theorem layer_charge (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (y : Finset Y) :
    reserve τ * ‖layerTable A C x τ y‖ ≤ decay τ * basisPrice A.price b y := by
  rw [← charged, mul_comm _ (decay τ), mul_assoc]
  exact mul_le_mul_of_nonneg_left (raised A C x τ ha c y) (decay_pos τ).le

theorem layer_norm (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (y : Finset Y) :
    ‖layerTable A C x τ y‖ ≤ decay τ * basisPrice A.price b y :=
  (le_mul_of_one_le_left (norm_nonneg _) (reserve_ge τ)).trans (layer_charge A C x τ ha c y)

theorem layer_summable (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (y : Finset Y) :
    Summable (fun τ => layerTable A C x τ y) :=
  Summable.of_norm_bounded ((decay_budget n).1.mul_right (basisPrice A.price b y))
    (fun τ => layer_norm A C x τ ha c y)

theorem layer_weight (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (y : Finset Y) :
    Summable (fun τ => reserve τ * ‖layerTable A C x τ y‖) ∧
    (∑' τ, reserve τ * ‖layerTable A C x τ y‖) ≤
      (1-Real.exp (-(1:ℝ)/4))⁻¹ ^ n * basisPrice A.price b y := by
  have t := (decay_budget n).1.mul_right (basisPrice A.price b y)
  have w : Summable (fun τ => reserve τ * ‖layerTable A C x τ y‖) :=
    Summable.of_nonneg_of_le (fun τ => mul_nonneg (zero_le_one.trans (reserve_ge τ)) (norm_nonneg _))
      (fun τ => layer_charge A C x τ ha c y) t
  refine ⟨w,(w.tsum_le_tsum (fun τ => layer_charge A C x τ ha c y) t).trans ?_⟩
  rw [tsum_mul_right]
  exact mul_le_mul_of_nonneg_right (decay_budget n).2 (basisPrice_nn A.nonneg _ _)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.layer_charge
#print axioms XuGap.SignedRows.layer_norm
#print axioms XuGap.SignedRows.layer_summable
#print axioms XuGap.SignedRows.layer_weight
