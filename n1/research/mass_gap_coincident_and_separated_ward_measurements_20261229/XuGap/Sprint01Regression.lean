import XuGap.Sprint01MixedCells
import XuGap.Sprint01WardReadout

/-!
# Exact checker reading and a fixed-input failure of the literal RAW plus

This is a CAR regression on two allowed mixed blocks with one fixed
skew test. It makes no assertion that this test is a Wilson tangent.
-/
noncomputable section
namespace XuGap.Sprint01.Fixed
open XuGap.Sprint01

theorem mixedFourRead :
    contract A (chartRead.four mixedKet 2 7) = cubic := by
  rw [testRead, fixedValues.2.2.1]
  simp only [mixedKet, cellFour, Readout.singles, cellPair, vacCell, emptyPair, emptyFour,
    OriginalMeasure.Occupied.unit_empty]
  simp (config := { decide := true }) only [edge, Idx, if_true, if_false, zero_mul, mul_zero,
    zero_add, add_zero, sub_zero, sub_self, one_mul, mul_one]
  norm_num [c, s]

def halfRead := contract A (fun j k => chartRead.L (chartRead.X 2 (chartRead.X 7
  (chartRead.col j (chartRead.col k mixedKet))))) / 2

theorem actualChecker : halfRead = 252/625 := by
  have he := checker chartRead (A := A) (B := B) consistent 2 7 fixedValues.2.1 remoteZero mixedKet
  have hr : tr B / 2 * P 2 7 - dotRow B 7 (P 2) = contact / 2 := by
    unfold contact singleRow
    ring
  rw [mixedFourRead, mixedPairs, hr, fixedValues.2.2.1, fixedValues.2.2.2] at he
  unfold halfRead
  rw [he]
  norm_num

def checkedRow := pack chartRead mixedKet A B 2 7 0 1

theorem measuredRegression :
    checkedRow.Q = 288/625 ∧ checkedRow.R = -216/625 ∧
    checkedRow.active = -2 * halfRead ∧
    checkedRow.opposite = -792/625 ∧
    2*checkedRow.Q + checkedRow.R = 72/125 ∧
    checkedRow.opposite - (2*checkedRow.Q + checkedRow.R) = -1152/625 := by
  have e : singleRow B (chartRead.pair mixedKet) 2 7 = -216/625 := by
    rw [mixedPairs]
    exact fixedValues.2.2.2
  simp only [Rows.active, Rows.opposite, checkedRow, pack, mixedFourRead, e,
    actualChecker, fixedValues.2.2.1]
  norm_num

end XuGap.Sprint01.Fixed
end

#print axioms XuGap.Sprint01.Fixed.mixedFourRead
#print axioms XuGap.Sprint01.Fixed.halfRead
#print axioms XuGap.Sprint01.Fixed.actualChecker
#print axioms XuGap.Sprint01.Fixed.checkedRow
#print axioms XuGap.Sprint01.Fixed.measuredRegression
