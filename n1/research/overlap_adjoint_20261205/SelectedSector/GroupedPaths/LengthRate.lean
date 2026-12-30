import GroupedPaths.OptimalRow
import Mathlib.Analysis.SpecialFunctions.Exp

/-! The two numerical rows can charge a length to every occurrence. The matching weight retains the sum of those lengths, including repeated reads. An accept has length zero. -/
namespace XuGap.GroupedPaths
noncomputable section
open scoped BigOperators
open ActualGeneratedPathRow851 ActualRecordPathAssignments851 ActualWickGeneratedBase851
open ActualSignedWickAssignmentRead851 ActualExteriorCoefficientRead851 ActualCanonicalOpenWord851
open ActualWickOrderedRecords851 ActualOrderedPathProduct851 MagneticGrid
variable {n : ℕ} {O : Fin n → Type} {P : (i : Fin n) → Fin n → Type}
    {Out : Type} [LinearOrder Out]
variable (lo : ∀ i, O i → ℝ) (lp : ∀ i j, P i j → ℝ)

def slotLength (i : Fin n) : SlotChoice (O := O) (P := P) i → ℝ
  | .inl x => lo i x
  | .inr (.inl x) => lp i x.1 x.2
  | .inr (.inr _) => 0

def lengthRead (d : ∀ i, SlotChoice (O := O) (P := P) i) :=
  ∑ i, slotLength lo lp i (d i)

theorem length_nonneg (ho : ∀ i p, 0 ≤ lo i p) (hp : ∀ i j p, 0 ≤ lp i j p)
    (d : ∀ i, SlotChoice (O := O) (P := P) i) : 0 ≤ lengthRead lo lp d := by
  apply Finset.sum_nonneg
  intro i _
  rcases d i with x | ⟨x | x⟩
  · exact ho i _
  · exact hp i _ _
  · exact le_rfl

variable (wo : ∀ i, O i → ℝ) (wp : ∀ i j, P i j → ℝ) (α h r : ℝ)

def openWeight (i : Fin n) (x : O i) := Real.exp (α * lo i x) * wo i x
def pairWeight (i j : Fin n) (x : P i j) := Real.exp (α * lp i j x) * wp i j x

theorem price_length (i : Fin n) (x : SlotChoice (O := O) (P := P) i) :
    price (openWeight lo wo α) (pairWeight lp wp α) h r i x =
      Real.exp (α * slotLength lo lp i x) * price wo wp h r i x := by
  rcases x with p | ⟨p | p⟩
  · simp [price, actualPathChoiceWeight, openWeight, slotLength, mul_assoc]
  · simp [price, actualPathChoiceWeight, pairWeight, slotLength, div_eq_mul_inv, mul_assoc]
  · simp [price, slotLength, actualPathChoiceWeight]

theorem product_length (d : ∀ i, SlotChoice (O := O) (P := P) i) :
    (∏ i, price (openWeight lo wo α) (pairWeight lp wp α) h r i (d i)) =
      Real.exp (α * lengthRead lo lp d) * ∏ i, price wo wp h r i (d i) := by
  simp_rw [price_length]
  rw [Finset.prod_mul_distrib, lengthRead, Finset.mul_sum, Real.exp_sum]

theorem erase_rate {s b : ℝ} (ha : 0 ≤ α)
    (ho : ∀ i p, 0 ≤ lo i p) (hp : ∀ i j p, 0 ≤ lp i j p)
    (hwo : ∀ i p, 0 ≤ wo i p) (hwp : ∀ i j p, 0 ≤ wp i j p)
    (row : Rows (openWeight lo wo α) (pairWeight lp wp α) s b) : Rows wo wp s b := by
  constructor
  · intro i u
    refine le_trans (Finset.sum_le_sum ?_) (row.opn i u)
    intro p _
    exact le_mul_of_one_le_left (hwo i p) (Real.one_le_exp_iff.mpr (mul_nonneg ha (ho i p)))
  · intro i u
    refine le_trans (Finset.sum_le_sum ?_) (row.pair i u)
    intro p _
    exact le_mul_of_one_le_left (hwp i p.1 p.2)
      (Real.one_le_exp_iff.mpr (mul_nonneg ha (hp i p.1 p.2)))

end
end XuGap.GroupedPaths
#print axioms XuGap.GroupedPaths.slotLength
#print axioms XuGap.GroupedPaths.lengthRead
#print axioms XuGap.GroupedPaths.length_nonneg
#print axioms XuGap.GroupedPaths.openWeight
#print axioms XuGap.GroupedPaths.pairWeight
#print axioms XuGap.GroupedPaths.price_length
#print axioms XuGap.GroupedPaths.product_length
#print axioms XuGap.GroupedPaths.erase_rate
