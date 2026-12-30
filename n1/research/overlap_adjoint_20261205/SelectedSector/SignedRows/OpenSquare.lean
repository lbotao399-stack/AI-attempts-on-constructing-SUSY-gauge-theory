import SignedRows.OpenTransfer

/-! Cauchy–Schwarz on the real sum over surviving subsets gives the exact second factor, without an output-dimension or factorial loss. -/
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

theorem subsets (S : Type) [Fintype S] (d : ℝ) :
    (∑ u : Finset S, d^u.card) = (1+d)^Fintype.card S := by
  simpa only [Finset.prod_const, Finset.card_univ, Finset.powerset_univ] using
    (Finset.prod_one_add (s := Finset.univ) (f := fun _ : S => d)).symm

theorem square_open_sum (v : Ext) (d : ℝ) :
    (∑ u : Finset S, ‖actualOutputCoefficient u v‖ * d^u.card)^2 ≤
      sizeSq v * (1+d^2)^Fintype.card S := by
  rw [← subsets S (d^2)]
  have hs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun u : Finset S => ‖actualOutputCoefficient u v‖) (fun u : Finset S => d^u.card)
  simpa only [sizeSq, ← pow_mul, Nat.mul_comm 2] using hs

theorem square_read {a : S → Y → ℂ} {p : S → Y → ℝ} (hp : ∀ i j, ‖a i j‖ ≤ p i j)
    (hh : 0 ≤ h) (hr : ∀ i, ∑ j, p i j ≤ s)
    (c : S → S → ℂ) (hc : ∀ i, ∑ j, ‖c i j‖^2 ≤ b^2) (w : List S)
    (hw : w.length = Fintype.card S) :
    (∑ y : Finset Y, h^y.card *
      ‖actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a c w y‖) ≤
       (Real.sqrt ((1+b^2)*(1+(h*s)^2)))^w.length := by
  let v := actualWickState (signedBasis S) (signedContraction S c) w
  refine (transfer_total hp hh hr v).trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  refine (square_open_sum v (h*s)).trans ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt (by positivity), mul_pow (1+b^2), ← hw]
  exact mul_le_mul_of_nonneg_right (wick_energy c w (fun i _ => hc i)) (by positivity)

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.subsets
#print axioms XuGap.SignedRows.square_open_sum
#print axioms XuGap.SignedRows.square_read
