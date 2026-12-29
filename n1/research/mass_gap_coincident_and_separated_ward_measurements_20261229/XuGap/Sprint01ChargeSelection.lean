import XuGap.Sprint01ParticleCount
import XuGap.OverlapIndex

/-! # Integer charge, the bare integrated mark and the second trace -/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

def signAt (i : Slot n) : ℤ := if i.2.1.val < 2 then 1 else -1

theorem signSpin (i : Slot n) : spinGrade i.2.1 = (signAt i : ℂ) := by
  unfold signAt
  generalize i.2.1 = k
  fin_cases k <;> norm_num [spinGrade, gradingSpin]

theorem countX (f : Test (Slot n)) :
    countOp n * slotX n f - slotX n f * countOp n = slotX n (f ᵥ* chir) := by
  have h₁ : chir * negChir n = -negChir n := by
    rw [chir_blocks, sub_mul, pos_neg, neg_quat.sq, zero_sub]
  have h₂ : chir * posJ n = posJ n := by
    rw [chir_blocks, sub_mul, neg_posJ, sub_zero, posJ, ← mul_assoc, pos_quat.sq]
  rw [x_particles, mul_add, add_mul, add_sub_add_comm, countDestroy, countCreate,
    x_particles, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul, h₁, h₂,
    Matrix.vecMul_neg, map_neg]

theorem countLetter (i : Slot n) :
    countOp n * slotX n (unitRow i) =
      (signAt i : ℂ) • slotX n (unitRow i) + slotX n (unitRow i) * countOp n := by
  have h := countX (unitRow i)
  rw [unit_chir, signSpin, map_smul] at h
  exact sub_eq_iff_eq_add.mp h

def word (l : List (Slot n)) : Mode (Slot n) := actWord (slotX n) (l.map unitRow)

def degree (l : List (Slot n)) : ℤ := (l.map signAt).sum

theorem countWord (l : List (Slot n)) :
    countOp n * word l = (degree l : ℂ) • word l + word l * countOp n := by
  induction l with
  | nil => simp [degree, word, actWord]
  | cons i l ih =>
    have hw : word (i::l) = slotX n (unitRow i) * word l := rfl
    have hd : degree (i::l) = signAt i + degree l := rfl
    rw [hw, hd, Int.cast_add, ← mul_assoc, countLetter, add_mul, smul_mul_assoc,
      mul_assoc, ih, mul_add, mul_smul_comm, add_smul, mul_assoc, add_assoc]

variable [NeZero n]

theorem numberDifference (U : Config n) : posChir n - wilsonSpace U = axialQ U := by
  rw [wilson_blocks, axialQ, mul_sub, mul_one, ← sub_sub, ← chir_blocks]

theorem degreeExact (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) (l : List r.slots)
    (hne : fockForm (reference r.geometry.n) (word l (original U)) ≠ 0) :
    degree l = indexValue r U := by
  have h := referenceCount r.geometry.even (word l (original U))
  rw [← Module.End.mul_apply, countWord, LinearMap.add_apply, LinearMap.smul_apply,
    Module.End.mul_apply, countFilled (original_filled ha), map_smul, map_add,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← add_mul] at h
  have he := eq_sub_of_add_eq (mul_right_cancel₀ hne h)
  rw [← Matrix.trace_sub, numberDifference, axial_index r U ha] at he
  exact_mod_cast he

omit [NeZero n] in
theorem chargeBlock (a b : Slot n) (hc : charge a b ≠ 0) : signAt a = signAt b := by
  simp only [charge, liftSpin] at hc
  split at hc
  · rw [charge_entries] at hc
    unfold signAt
    generalize a.2.1 = i, b.2.1 = j at *
    fin_cases i <;> fin_cases j <;> norm_num at *
  · exact (hc rfl).elim

omit [NeZero n] in
theorem markSum :
    uniformMark n = (-(2:ℂ)⁻¹) • ∑ a : Slot n, ∑ b : Slot n,
      charge a b • (slotX n (unitRow a) * slotX n (unitRow b)) := by
  unfold uniformMark
  congr 1
  apply sum_congr rfl
  intro a _
  rw [← coordinateSum (slotX n) (unitRow a ᵥ* charge), Finset.mul_sum]
  simp only [unitRow, Matrix.single_one_vecMul, mul_smul_comm]

variable (r : XuGap.ActualU1FiniteRegulator) (U : r.gaugeConfig)
    (ha : gaugeDensity r.beta U ≠ 0) (hν : (4 : ℤ) ∣ indexValue r U)
include ha hν

theorem unmarkedVanish (l : List r.slots) (hc : ¬ (4 : ℤ) ∣ degree l) :
    fockForm (reference r.geometry.n) (word l (original U)) = 0 := by
  by_contra hn
  exact hc ((degreeExact r U ha l hn).symm ▸ hν)

theorem markedVanish (l : List r.slots) (hc : (4 : ℤ) ∣ degree l) :
    fockForm (reference r.geometry.n) (word l (uniformMark r.geometry.n (original U))) = 0 := by
  rw [markSum, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul]
  apply mul_eq_zero_of_right
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
  apply sum_eq_zero
  intro a _
  apply sum_eq_zero
  intro b _
  by_cases hz : charge a b = 0
  · rw [hz, zero_mul]
  apply mul_eq_zero_of_right
  have he : word (l ++ [a,b]) =
      word l * (slotX r.geometry.n (unitRow a) * slotX r.geometry.n (unitRow b)) := by
    simp [word, actWord]
  rw [← Module.End.mul_apply, ← he]
  apply unmarkedVanish r U ha hν
  have hs := chargeBlock a b hz
  have hd : degree (l ++ [a,b]) = degree l + (signAt a + signAt b) := by
    simp [degree]
  rw [hd, hs]
  have hpm : signAt b = 1 ∨ signAt b = -1 := by unfold signAt; split <;> simp
  omega

theorem vacuumMark :
    fockForm (reference r.geometry.n) (uniformMark r.geometry.n (original U)) = 0 := by
  exact markedVanish r U ha hν [] (by simp [degree])

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.signAt
#print axioms XuGap.Sprint01.signSpin
#print axioms XuGap.Sprint01.countX
#print axioms XuGap.Sprint01.countLetter
#print axioms XuGap.Sprint01.word
#print axioms XuGap.Sprint01.degree
#print axioms XuGap.Sprint01.countWord
#print axioms XuGap.Sprint01.numberDifference
#print axioms XuGap.Sprint01.degreeExact
#print axioms XuGap.Sprint01.chargeBlock
#print axioms XuGap.Sprint01.markSum
#print axioms XuGap.Sprint01.unmarkedVanish
#print axioms XuGap.Sprint01.markedVanish
#print axioms XuGap.Sprint01.vacuumMark
