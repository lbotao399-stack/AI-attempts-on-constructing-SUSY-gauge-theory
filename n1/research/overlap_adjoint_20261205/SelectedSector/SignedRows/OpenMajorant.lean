import SignedRows.OpenInsertion
import SignedRows.Adjoint
import OriginalActualWickTablePolynomial851

/-! A nonnegative bound for each output can be fixed before the matrix entries or field are chosen. Its support excludes repeated exterior labels. -/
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
variable {ι : Type} {s h : ℝ}

def openPrice (p : ι → S → ℝ) : List ι → Finset S → ℝ
  | [], y => if y = ∅ then 1 else 0
  | i::w, y => ∑ j, p i j * ∑ u, openPrice p w u * insertPrice j u y

theorem openPrice_nn {p : ι → S → ℝ} (hp : ∀ i j, 0 ≤ p i j) (w : List ι) (y : Finset S) :
    0 ≤ openPrice p w y := by
  induction w generalizing y with
  | nil => simp only [openPrice]; split <;> norm_num
  | cons i w ih =>
    rw [openPrice]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hp i j)
      (Finset.sum_nonneg fun u _ => mul_nonneg (ih u) (price_nn j u y))

theorem create_price (i : S) (x : Ext) (y : Finset S) :
    ‖actualOutputCoefficient y (create i x)‖ ≤
      ∑ u, ‖actualOutputCoefficient u x‖ * insertPrice i u y := by
  conv_lhs => rw [expand_state x]
  rw [create_sum, map_sum]
  refine (norm_sum_le _ _).trans ?_
  exact Finset.sum_le_sum fun u _ => by
    rw [create_smul, map_smul, smul_eq_mul, norm_mul, insertPrice]

def kernel (a : ι → S → ℂ) :=
  actualOpenKernel (fun _ => (Finset.univ : Finset S).toList) a (fun _ q => q) (signedBasis S)

theorem kernel_add (a : ι → S → ℂ) (i : ι) (w : List ι) :
    openProduct (kernel a) (i::w) = ∑ j, a i j • create j (openProduct (kernel a) w) := by
  have e : kernel a i = ∑ j, a i j • signedBasis S j := by
    simp only [kernel, actualOpenKernel, Finset.sum_map_toList]
  rw [openProduct, e, map_sum, Finset.sum_mul]
  simp only [map_smul, smul_mul_assoc, create]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.openPrice
#print axioms XuGap.SignedRows.openPrice_nn
#print axioms XuGap.SignedRows.create_price
#print axioms XuGap.SignedRows.kernel
#print axioms XuGap.SignedRows.kernel_add
