import SignedRows.Adjoint

/-! For a complex ordered pair row, keep the evaluation linear on creators. Its adjoint uses the conjugate row. -/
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

def contract (c : S → S → ℂ) (i : S) : Ext →ₗ[ℂ] Ext :=
  CliffordAlgebra.contractLeft (Q := Q0) (signedContraction S c i)

def partner (c : S → S → ℂ) (i : S) (v : Ext) : Ext :=
  ∑ j, conj (c i j) • create j v

theorem dual_row (c : S → S → ℂ) (i : S) :
    signedContraction S c i =
      ∑ j, c i j • signedContraction S (fun j k => if j=k then 1 else 0) j := by
  apply (Finsupp.basisSingleOne (R := ℂ) (ι := S)).ext
  intro k
  change signedContraction S c i (signedBasis S k) = _
  rw [actualSignedContractionRead, LinearMap.sum_apply]
  change _ = ∑ j, (c i j • signedContraction S (fun j k => if j=k then 1 else 0) j) (signedBasis S k)
  simp [actualSignedContractionRead]

theorem contract_eq (c : S → S → ℂ) (i : S) (v : Ext) :
    contract c i v = ∑ j, c i j • eraseAt j v := by
  simp only [contract, dual_row c i, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    eraseAt]

theorem partner_adjoint (c : S → S → ℂ) (i : S) (x y : Ext) :
    form (contract c i x) y = form x (partner c i y) := by
  rw [contract_eq, form_first_sum, partner, form_sum]
  exact Finset.sum_congr rfl fun _ _ => by rw [form_first, form_smul, erase_adjoint]

theorem contract_adjoint (c : S → S → ℂ) (i : S) (x y : Ext) :
    form (partner c i x) y = form x (contract c i y) := by
  rw [← form_swap, ← partner_adjoint, form_swap]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.contract
#print axioms XuGap.SignedRows.partner
#print axioms XuGap.SignedRows.dual_row
#print axioms XuGap.SignedRows.contract_eq
#print axioms XuGap.SignedRows.partner_adjoint
#print axioms XuGap.SignedRows.contract_adjoint
