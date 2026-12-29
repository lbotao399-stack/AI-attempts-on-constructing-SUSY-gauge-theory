import XuGap.Sprint01MassCommutator
import XuGap.VolumeDescent

/-!
# Infinitesimal mass generator in the field-dual representation

The extra creation term in the left factor implements the change of
external-leg units. Its vacuum matrix element vanishes. On a filled
top test the whole generator vanishes, fixing the derivative's scale.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

theorem minusMode (c : ℂ) (F : Mode (Slot n)) : (-c) • F = -(c • F) := neg_smul c F

def massGenerator (n : ℕ) : Mode (Slot n) :=
  (-(2:ℂ)⁻¹) • ∑ a : Slot n, originalColumn n (unitRow a) * slotX n (unitRow a ᵥ* charge)

theorem acrossPair {R : Type} [Ring R] [Algebra ℂ R] (x a b : R) (c d : ℂ)
    (ha : x * a + a * x = c • (1:R)) (hb : x * b + b * x = d • (1:R)) :
    x * (a * b) = a * b * x + (c • b - d • a) := by
  rw [← mul_assoc, eq_sub_of_add_eq ha, sub_mul, smul_mul_assoc, one_mul,
    mul_assoc, eq_sub_of_add_eq hb, mul_sub, mul_smul_comm, mul_one, mul_assoc]
  abel

theorem xColumn (f g : Test (Slot n)) :
    slotX n f * originalColumn n g + originalColumn n g * slotX n f =
      ((g ᵥ* charge) ⬝ᵥ f) • (1 : Mode (Slot n)) := by
  rw [column_formula, mul_add, add_mul, add_add_add_comm, slotXX, zero_add, slotXY]

theorem columnColumn (f g : Test (Slot n)) :
    originalColumn n f * originalColumn n g + originalColumn n g * originalColumn n f = 0 := by
  rw [column_formula f, add_mul, mul_add, add_add_add_comm, xColumn, column_formula g,
    mul_add, add_mul, add_add_add_comm, slotYY, add_zero, add_comm (_ * _) (_ * _),
    slotXY, skew_tests charge_transpose, minusMode, neg_add_cancel]

theorem chargePair (f g : Test (Slot n)) :
    (f ᵥ* charge) ⬝ᵥ (g ᵥ* charge) = f ⬝ᵥ g := by
  rw [skew_tests charge_transpose, Matrix.vecMul_vecMul, charge_square,
    Matrix.vecMul_neg, Matrix.vecMul_one, neg_dotProduct, neg_neg, dotProduct_comm]

theorem xGenerator (f : Test (Slot n)) :
    slotX n f * massGenerator n = massGenerator n * slotX n f +
      (-(2:ℂ)⁻¹) • slotX n f := by
  have move (a : Slot n) :
      slotX n f * (originalColumn n (unitRow a) * slotX n (unitRow a ᵥ* charge)) =
      originalColumn n (unitRow a) * slotX n (unitRow a ᵥ* charge) * slotX n f +
        ((unitRow a ᵥ* charge) ⬝ᵥ f) • slotX n (unitRow a ᵥ* charge) := by
    have h := acrossPair (slotX n f) (originalColumn n (unitRow a))
      (slotX n (unitRow a ᵥ* charge)) _ 0 (xColumn _ _) (by rw [slotXX, zero_smul])
    simpa only [zero_smul, sub_zero] using h
  have hsum : ∑ a, ((unitRow a ᵥ* charge) ⬝ᵥ f) • slotX n (unitRow a ᵥ* charge) =
      slotX n f := by
    have h := congrArg ((slotX n).comp (charge (n := n)).vecMulLinear)
      (unitExpansion (f ᵥ* charge))
    simp only [map_sum, map_smul, LinearMap.comp_apply, Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul, charge_square, Matrix.vecMul_neg, Matrix.vecMul_one, map_neg] at h
    simp only [skew_tests charge_transpose (unitRow _), minusMode, sum_neg_distrib, h, neg_neg]
  unfold massGenerator
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [move, sum_add_distrib, hsum, smul_add]

theorem columnGenerator (f : Test (Slot n)) :
    originalColumn n f * massGenerator n = massGenerator n * originalColumn n f +
      (2:ℂ)⁻¹ • originalColumn n f := by
  have move (a : Slot n) :
      originalColumn n f * (originalColumn n (unitRow a) * slotX n (unitRow a ᵥ* charge)) =
      originalColumn n (unitRow a) * slotX n (unitRow a ᵥ* charge) * originalColumn n f +
        -((f ⬝ᵥ unitRow a) • originalColumn n (unitRow a)) := by
    have h := acrossPair (originalColumn n f) (originalColumn n (unitRow a))
      (slotX n (unitRow a ᵥ* charge)) 0 (f ⬝ᵥ unitRow a) (by rw [columnColumn, zero_smul])
      (by rw [add_comm, xColumn, chargePair])
    simpa only [zero_smul, zero_sub] using h
  have h := congrArg (originalColumn n) (unitExpansion f)
  simp only [map_sum, map_smul] at h
  unfold massGenerator
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [move, sum_add_distrib, sum_neg_distrib, h, smul_add, smul_neg, minusMode, neg_neg]

variable [NeZero n]

theorem generatorVacuum (e : Even n) (V : Ket (Slot n)) :
    fockForm (reference n) (massGenerator n V) =
      fockForm (reference n) (uniformMark n V) := by
  simp only [massGenerator, uniformMark, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, map_smul, map_sum, column_formula, LinearMap.add_apply, map_add,
    reference_creation e, add_zero]

theorem generatorTop (V : Ket (Slot n)) :
    massGenerator n V (volumeBra n) = 0 := by
  have hz (f : Test (Slot n)) : raw f (volumeBra n) = 0 := by
    rw [volumeBra, raw_apply, ← blade_snoc]
    apply blade_excess
    rw [Fintype.card_congr (slotOrder n), Fintype.card_fin]
    exact Nat.lt_succ_self _
  simp only [massGenerator, LinearMap.smul_apply, LinearMap.sum_apply,
    Module.End.mul_apply, column_apply, hz, map_zero, mul_zero, sum_const_zero, smul_zero]

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.minusMode
#print axioms XuGap.Sprint01.massGenerator
#print axioms XuGap.Sprint01.acrossPair
#print axioms XuGap.Sprint01.xColumn
#print axioms XuGap.Sprint01.columnColumn
#print axioms XuGap.Sprint01.chargePair
#print axioms XuGap.Sprint01.xGenerator
#print axioms XuGap.Sprint01.columnGenerator
#print axioms XuGap.Sprint01.generatorVacuum
#print axioms XuGap.Sprint01.generatorTop
