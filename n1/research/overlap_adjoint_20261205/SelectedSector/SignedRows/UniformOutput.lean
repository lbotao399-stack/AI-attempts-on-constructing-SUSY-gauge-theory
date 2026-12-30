import SignedRows.OpenSquare

/-! A single family of majorants works for all fields sharing the open prices and ordered square bound. The supremum may be taken separately at each exterior output. -/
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

def basisPrice (p : S → Y → ℝ) (b : ℝ) (y : Finset Y) :=
  (Real.sqrt (1+b^2))^Fintype.card S * ∑ u : Finset S, openPrice p (u.sort (· ≤ ·)) y

theorem basisPrice_nn {p : S → Y → ℝ} (hp : ∀ i j, 0 ≤ p i j) (b : ℝ) (y : Finset Y) :
    0 ≤ basisPrice p b y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => openPrice_nn hp _ _)

theorem basisPrice_bound {a : S → Y → ℂ} {p : S → Y → ℝ} (hp : ∀ i j, ‖a i j‖ ≤ p i j)
    (c : S → S → ℂ) (hc : ∀ i, ∑ j, ‖c i j‖^2 ≤ b^2) (w : List S)
    (hw : w.length = Fintype.card S) (y : Finset Y) :
    ‖actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c w y‖ ≤ basisPrice p b y := by
  refine (transfer_single hp (actualWickState (signedBasis S) (signedContraction S c) w) y).trans ?_
  rw [basisPrice, Finset.mul_sum, ← hw]
  exact Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right
    (wick_coordinate c w (fun i _ => hc i) u) (openPrice_nn (fun i j =>
      (norm_nonneg _).trans (hp i j)) _ _)

theorem basisPrice_total {p : S → Y → ℝ} (h0 : ∀ i j, 0 ≤ p i j)
    (hh : 0 ≤ h) (hr : ∀ i, ∑ j, p i j ≤ s) (b : ℝ) :
    (∑ y : Finset Y, h^y.card * basisPrice p b y) ≤
       (Real.sqrt (1+b^2)*(1+h*s))^Fintype.card S := by
  simp only [basisPrice, mul_left_comm _ ((Real.sqrt (1+b^2))^Fintype.card S)]
  rw [← Finset.mul_sum, mul_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, ← subsets S (h*s)]
  exact Finset.sum_le_sum fun u _ => by
    simpa only [Finset.length_sort] using open_total h0 hh hr (u.sort (· ≤ ·))

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.basisPrice
#print axioms XuGap.SignedRows.basisPrice_nn
#print axioms XuGap.SignedRows.basisPrice_bound
#print axioms XuGap.SignedRows.basisPrice_total
