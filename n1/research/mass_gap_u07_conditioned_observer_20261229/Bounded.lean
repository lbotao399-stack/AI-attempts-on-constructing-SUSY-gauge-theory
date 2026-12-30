import PairObserver.Diagonal
import PairObserver.Circle

/-! Difference of two massive circle points and its total block variation. -/
noncomputable section
namespace PairObserver
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Matrix Finset
open scoped Matrix.L2OpNorm InnerProductSpace
variable {ι σ : Type} [Fintype ι] [DecidableEq ι] [Fintype σ]
open VacuumRank
variable (E : Resolution ι σ)
  {α : Type} [Fintype α] [DecidableEq α]
  {K : Matrix ι ι ℂ} {U : Matrix α ι ℂ} {J : Matrix α α ℂ}
  (x y : vec ι) {m : ℝ}

theorem mass_contraction (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) :
    m * ‖K‖ ≤ 1 := by
  have a := (circle _ (mass_circle r)).1
  rwa [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at a

theorem diameter (hm : 0 < m)
    (r : K + Kᴴ = (2 * (m:ℂ)) • (K * Kᴴ)) {B : Matrix ι ι ℂ}
    (s : B + Bᴴ = (2 * (m:ℂ)) • (B * Bᴴ)) :
    m * ‖K - B‖ ≤ 1 := by
  have a := reflection _ (mass_circle r)
  have b := reflection _ (mass_circle s)
  have c := (norm_sub_le _ _).trans (add_le_add b a)
  rw [show 1 - (2:ℂ) • (m:ℂ) • B - (1 - (2:ℂ) • (m:ℂ) • K) =
      (2:ℂ) • (m:ℂ) • (K-B) by module, norm_smul, norm_smul, Complex.norm_ofNat,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hm] at c
  linarith

theorem narrow_var (B : Matrix ι α ℂ) (C : Matrix α ι ℂ) :
    variation E (B * C) x y ≤
      ‖x‖ * ‖y‖ * (Real.sqrt (Fintype.card α) * ‖B * C‖) := by
  refine (var_hs _ _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  simpa only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)] using
    Real.sqrt_le_sqrt (narrow B C)

#print axioms PairObserver.mass_contraction
#print axioms PairObserver.diameter
#print axioms PairObserver.narrow_var

end PairObserver
end
