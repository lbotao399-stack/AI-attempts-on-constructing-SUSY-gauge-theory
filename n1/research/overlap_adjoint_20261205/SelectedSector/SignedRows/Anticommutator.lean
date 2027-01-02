import SignedRows.Contraction

/-! Diagonal CAR for the creation at the current occurrence and contraction by its entire row. No antisymmetry or diagonal condition on the ordered table is used. -/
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

omit [Fintype S] in
theorem contract_create (c : S → S → ℂ) (i j : S) (v : Ext) :
    contract c i (create j v) = c i j • v - create j (contract c i v) := by
  unfold contract create
  rw [CliffordAlgebra.contractLeft_ι_mul, actualSignedContractionRead]

omit [Fintype S] in
theorem erase_contract (c : S → S → ℂ) (i : S) (v : Ext) :
    eraseAt i (contract c i v) = -contract c i (eraseAt i v) :=
  CliffordAlgebra.contractLeft_comm _ _ _

theorem create_partner (c : S → S → ℂ) (i : S) (v : Ext) :
    create i (partner c i v) = -partner c i (create i v) := by
  rw [partner, partner, create_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [create_smul, ← smul_neg]
  unfold create
  rw [← mul_assoc, actualExteriorSwap (signedBasis S), neg_mul, mul_assoc]

theorem contract_partner (c : S → S → ℂ) (i : S) (v : Ext) :
    contract c i (partner c i v) =
      ((∑ j, ‖c i j‖^2 : ℝ) : ℂ) • v - partner c i (contract c i v) := by
  rw [partner, partner, map_sum, Complex.ofReal_sum, Finset.sum_smul,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, contract_create, smul_sub, smul_smul, mul_comm, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]

def applyRow (c : S → S → ℂ) (i : S) (v : Ext) : Ext := create i v + contract c i v
def applyAdjoint (c : S → S → ℂ) (i : S) (v : Ext) : Ext := eraseAt i v + partner c i v

theorem car (c : S → S → ℂ) (i : S) (v : Ext) :
    applyAdjoint c i (applyRow c i v) + applyRow c i (applyAdjoint c i v) =
      ((1+∑ j, ‖c i j‖^2 : ℝ) : ℂ) • v := by
  have h1 (j : S) (x y : Ext) : create j (x+y) = create j x + create j y := mul_add _ _ _
  have h2 (x y : Ext) : partner c i (x+y) = partner c i x + partner c i y := by
    simp only [partner, h1, smul_add, Finset.sum_add_distrib]
  simp only [applyRow, applyAdjoint, map_add, h1, h2, erase_create, ↓reduceIte, one_smul,
    erase_contract, create_partner, contract_partner, Complex.ofReal_add, Complex.ofReal_one,
    add_smul]
  abel

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.contract_create
#print axioms XuGap.SignedRows.erase_contract
#print axioms XuGap.SignedRows.create_partner
#print axioms XuGap.SignedRows.contract_partner
#print axioms XuGap.SignedRows.applyRow
#print axioms XuGap.SignedRows.applyAdjoint
#print axioms XuGap.SignedRows.car
