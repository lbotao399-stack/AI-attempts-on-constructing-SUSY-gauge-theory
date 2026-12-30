import SignedRows.LayerLimit
import SignedRows.SignedTable

/-! Divide by the input letter weight and keep exactly the output weight of the original numerical polynomial. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open GroupedPaths ActualWickTablePolynomial851
variable {Ω Y : Type} [Fintype Y] [LinearOrder Y] {n : ℕ} {α s b h : ℝ}
  (A : Paths Ω α (Fin n) Y) (C : Paths Ω α (Fin n) (Fin n))
  (x : Ω) (τ : Fin n → ℕ)

open ActualWickLetterWeight851

def scaledLayer (h : ℝ) (y : Finset Y) :=
  (h:ℂ)^y.card * layerTable A C x τ y / (h:ℂ)^n

def layerPrice (b h : ℝ) (y : Finset Y) :=
  decay τ * (h^y.card * basisPrice A.price b y / h^n)

theorem scaled_exact (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (hh : 0 < h)
    (y : Finset Y) :
    HasSum (fun τ => scaledLayer A C x τ h y)
      (actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
        (A.read x) (fun i j => C.read x i j / (h:ℂ)^2) (List.finRange n) y) := by
  have v := Complex.ofReal_ne_zero.mpr hh.ne'
  have eq := actualTableLetterWeight (fun _ => (Finset.univ : Finset Y).toList)
    (A.read x) (C.read x) (List.finRange n) y (h:ℂ) v
  rw [List.length_finRange] at eq
  have p := ((layer_exact A C x ha c y).mul_left ((h:ℂ)^y.card)).div_const ((h:ℂ)^n)
  rw [← eq, mul_div_cancel_left₀ _ (pow_ne_zero _ v)] at p
  exact p

theorem scaled_charge (ha : 0 ≤ α) (c : ∀ i, ∑ j, C.price i j ^ 2 ≤ b^2) (hh : 0 < h)
    (y : Finset Y) :
    reserve τ * ‖scaledLayer A C x τ h y‖ ≤ layerPrice A τ b h y := by
  rw [scaledLayer, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh, layerPrice, ← mul_div_assoc, ← mul_div_assoc,
    mul_left_comm (reserve τ), mul_left_comm (decay τ)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (layer_charge A C x τ ha c y) (pow_nonneg hh.le _)) (pow_nonneg hh.le _)

theorem layerPrice_nn (hh : 0 < h) (y : Finset Y) : 0 ≤ layerPrice A τ b h y :=
  mul_nonneg (decay_pos τ).le (div_nonneg (mul_nonneg (pow_nonneg hh.le _)
    (basisPrice_nn A.nonneg b y)) (pow_nonneg hh.le _))

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.scaledLayer
#print axioms XuGap.SignedRows.layerPrice
#print axioms XuGap.SignedRows.scaled_exact
#print axioms XuGap.SignedRows.scaled_charge
#print axioms XuGap.SignedRows.layerPrice_nn
