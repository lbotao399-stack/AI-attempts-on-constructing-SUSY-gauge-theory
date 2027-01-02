import SignedRows.Insertion

/-! A surviving signed coordinate either inserts into an exterior output with the stipulated weight or gives zero by collision. -/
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

def insertPrice (i : S) (u y : Finset S) : ℝ :=
  ‖actualOutputCoefficient y (create i (actualOutputBasis u))‖

omit [Fintype S] in
theorem price_nn (i : S) (u y : Finset S) : 0 ≤ insertPrice i u y := norm_nonneg _

omit [Fintype S] in
theorem coord_price (u y : Finset S) :
    ‖actualOutputCoefficient y (actualOutputBasis u)‖ = if u=y then 1 else 0 := by
  by_cases he : u = y <;> simp [actualOutputCoefficient, he]

theorem insert_price (i : S) (u : Finset S) {h : ℝ} (hh : 0 ≤ h) :
    ∑ y : Finset S, h^y.card * insertPrice i u y ≤ h * h^u.card := by
  by_cases hu : i ∈ u
  · simp only [insertPrice, (occupied i u hu).choose_spec.2.2.2, map_zero, norm_zero, mul_zero,
      Finset.sum_const_zero]
    positivity
  obtain ⟨z,hz,e⟩ := insertion i u hu
  simp only [insertPrice, e, map_smul, smul_eq_mul, norm_mul, hz, coord_price,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.card_insert_of_notMem hu, pow_succ', le_refl]

theorem expand_state (x : Ext) :
    x = ∑ u, actualOutputCoefficient u x • actualOutputBasis u :=
  ((actualOutputBasis (O := S)).sum_repr x).symm

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.insertPrice
#print axioms XuGap.SignedRows.price_nn
#print axioms XuGap.SignedRows.coord_price
#print axioms XuGap.SignedRows.insert_price
#print axioms XuGap.SignedRows.expand_state
