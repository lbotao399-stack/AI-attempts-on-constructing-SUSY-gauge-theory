import SignedRows.OpenEstimate
import SignedRows.OrderedEnergy

/-! Push the signed occurrence coefficients to the original ordered output table. The order and collision rule are exactly those of the donor exterior algebra. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
open scoped ComplexConjugate
variable {S : Type} [LinearOrder S]
local notation "V" => S →₀ ℂ
local notation "Ext" => ExteriorAlgebra ℂ (S →₀ ℂ)
local notation "Q0" => (0 : QuadraticForm ℂ (S →₀ ℂ))
variable [Fintype S]
open ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
variable {Y : Type} [LinearOrder Y] [Fintype Y] {s h b : ℝ}

def atOutput (a : S → Y → ℂ) (v : Ext) (y : Finset Y) : ℂ :=
  actualOutputCoefficient y (actualOpenTransfer (kernel a) v)

theorem transfer_eq (a : S → Y → ℂ) (v : Ext) (y : Finset Y) :
    atOutput a v y = ∑ u : Finset S, actualOutputCoefficient u v *
      actualOutputCoefficient y (openProduct (kernel a) (u.sort (· ≤ ·))) := by
  unfold atOutput
  conv_lhs => rw [expand_state v]
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [map_smul, map_smul, smul_eq_mul, sorted_word u, actualOpenTransferWord]

theorem transfer_single {a : S → Y → ℂ} {p : S → Y → ℝ} (hp : ∀ i j, ‖a i j‖ ≤ p i j)
    (v : Ext) (y : Finset Y) :
    ‖atOutput a v y‖ ≤ ∑ u : Finset S, ‖actualOutputCoefficient u v‖ *
      openPrice p (u.sort (· ≤ ·)) y := by
  rw [transfer_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (open_le hp _ _) (norm_nonneg _)

theorem transfer_total {a : S → Y → ℂ} {p : S → Y → ℝ} (hp : ∀ i j, ‖a i j‖ ≤ p i j)
    (hh : 0 ≤ h) (hr : ∀ i, ∑ j, p i j ≤ s) (v : Ext) :
    (∑ y : Finset Y, h^y.card * ‖atOutput a v y‖) ≤
      ∑ u : Finset S, ‖actualOutputCoefficient u v‖ * (h*s)^u.card := by
  refine (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (transfer_single hp v y)
    (pow_nonneg hh y.card)).trans ?_
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro u _
  simp_rw [mul_left_comm _ ‖actualOutputCoefficient u v‖]
  rw [← Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [Finset.length_sort] using
    open_total (fun i j => (norm_nonneg _).trans (hp i j)) hh hr (u.sort (· ≤ ·))

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.atOutput
#print axioms XuGap.SignedRows.transfer_eq
#print axioms XuGap.SignedRows.transfer_single
#print axioms XuGap.SignedRows.transfer_total
