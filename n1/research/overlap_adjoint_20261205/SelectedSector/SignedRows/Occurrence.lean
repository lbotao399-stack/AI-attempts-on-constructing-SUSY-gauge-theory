import OriginalActualExteriorCoefficientRead851

/-! Use the actual signed occurrence basis of the ordered Wick recursion. Creation and deletion are operations on that same exterior algebra. -/
namespace XuGap.SignedRows
noncomputable section
open scoped BigOperators
open ActualWickOrderedRecords851 ActualCanonicalOpenWord851 ActualExteriorCoefficientRead851
open scoped ComplexConjugate
variable {S : Type} [LinearOrder S]
local notation "V" => S →₀ ℂ
local notation "Ext" => ExteriorAlgebra ℂ (S →₀ ℂ)
local notation "Q0" => (0 : QuadraticForm ℂ (S →₀ ℂ))

def create (i : S) (v : Ext) : Ext :=
  CliffordAlgebra.ι Q0 (signedBasis S i) * v

def eraseAt (i : S) : Ext →ₗ[ℂ] Ext :=
  CliffordAlgebra.contractLeft (Q := Q0)
    (signedContraction S (fun i j => if i = j then 1 else 0) i)

theorem erase_create (i j : S) (v : Ext) :
    eraseAt i (create j v) = (if i=j then (1:ℂ) else 0) • v - create j (eraseAt i v) := by
  unfold eraseAt create
  rw [CliffordAlgebra.contractLeft_ι_mul, actualSignedContractionRead]

theorem erase_missing_word (i : S) (w : List S) (h : i ∉ w) :
    eraseAt i (openProduct (signedBasis S) w) = 0 := by
  induction w with
  | nil => simp [eraseAt, openProduct]
  | cons j w ih =>
    have h' : i ≠ j ∧ i ∉ w := by simpa using h
    rw [show openProduct (signedBasis S) (j::w) = create j (openProduct (signedBasis S) w)
      from rfl, erase_create, if_neg h'.1, ih h'.2]
    simp [create]

theorem sorted_word (u : Finset S) :
    actualOutputBasis u = openProduct (signedBasis S) (u.sort (· ≤ ·)) := by
  simpa only [Finset.sort_toFinset] using
    actualSortedOpenBasis (u.sort (· ≤ ·)) u.sortedLT_sort.pairwise

theorem erase_missing (i : S) (u : Finset S) (h : i ∉ u) :
    eraseAt i (actualOutputBasis u) = 0 := by
  rw [sorted_word]
  exact erase_missing_word i _ (by simpa using h)

theorem create_twice (i : S) (v : Ext) : create i (create i v) = 0 := by
  simp [create, ← mul_assoc, CliffordAlgebra.ι_sq_scalar]

end
end XuGap.SignedRows
#print axioms XuGap.SignedRows.create
#print axioms XuGap.SignedRows.eraseAt
#print axioms XuGap.SignedRows.erase_create
#print axioms XuGap.SignedRows.erase_missing_word
#print axioms XuGap.SignedRows.sorted_word
#print axioms XuGap.SignedRows.erase_missing
#print axioms XuGap.SignedRows.create_twice
