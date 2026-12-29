import XuGap.Sprint01MeasuredCAR

/-!
# The constant bare mass insertion on the original occupied ket

Rows are complex bilinear. In particular the second row of each pair is
e_a C, with no complex conjugation. This is the coefficient of m in
exp(-m Xᵀ C X / 2), before any blocking or normalization.
-/
noncomputable section
namespace XuGap.Sprint01
open Finset
open scoped Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied

variable {n : ℕ}

def uniformMark (n : ℕ) : Mode (Slot n) :=
  (-(2:ℂ)⁻¹) • ∑ a : Slot n, slotX n (unitRow a) * slotX n (unitRow a ᵥ* charge)

theorem crossEven {R : Type} [Ring R] (x a b : R)
    (ha : x * a + a * x = 0) (hb : x * b + b * x = 0) :
    x * (a * b) = a * b * x := by
  rw [← mul_assoc, eq_neg_of_add_eq_zero_left ha, neg_mul, mul_assoc,
    eq_neg_of_add_eq_zero_left hb, mul_neg, neg_neg, mul_assoc]

theorem xAcross (f u v : Test (Slot n)) :
    slotX n f * (slotX n u * slotX n v) =
      (slotX n u * slotX n v) * slotX n f :=
  crossEven _ _ _ (slotXX f u) (slotXX f v)

theorem yAcross (z u v : Test (Slot n)) :
    slotY n z * (slotX n u * slotX n v) =
      (slotX n u * slotX n v) * slotY n z +
        ((z ⬝ᵥ u) • slotX n v - (z ⬝ᵥ v) • slotX n u) := by
  rw [← mul_assoc, eq_sub_of_add_eq' (slotXY u z), sub_mul, smul_mul_assoc, one_mul,
    mul_assoc, eq_sub_of_add_eq' (slotXY v z), mul_sub, mul_smul_comm, mul_one,
    mul_assoc]
  abel

theorem unitExpansion (z : Test (Slot n)) : ∑ a, (z ⬝ᵥ unitRow a) • unitRow a = z := by
  funext i
  simp [Finset.sum_apply, unitRow, Pi.single_apply, dotProduct]

theorem markedX (f : Test (Slot n)) :
    slotX n f * uniformMark n = uniformMark n * slotX n f := by
  unfold uniformMark
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [xAcross]

theorem markedY (z : Test (Slot n)) :
    slotY n z * uniformMark n = uniformMark n * slotY n z - slotX n (z ᵥ* charge) := by
  have h₁ : ∑ a, (z ⬝ᵥ unitRow a) • slotX n (unitRow a ᵥ* charge) =
      slotX n (z ᵥ* charge) := by
    have hh := congrArg ((slotX n).comp (charge (n := n)).vecMulLinear) (unitExpansion z)
    simp only [map_sum, map_smul] at hh
    exact hh
  have h₂ : ∑ a, (z ⬝ᵥ (unitRow a ᵥ* charge)) • slotX n (unitRow a) =
      -slotX n (z ᵥ* charge) := by
    have hh := congrArg (slotX n) (unitExpansion (z ᵥ* charge))
    simp only [map_sum, map_smul] at hh
    rw [← hh, ← sum_neg_distrib]
    apply sum_congr rfl
    intro a _
    rw [dotProduct_comm, skew_tests charge_transpose]
    exact neg_smul ((z ᵥ* charge) ⬝ᵥ unitRow a) (slotX n (unitRow a))
  unfold uniformMark
  rw [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
  simp only [yAcross, sum_add_distrib, sum_sub_distrib, h₁, h₂, smul_add]
  rw [sub_neg_eq_add, ← two_smul ℂ, smul_smul, neg_mul,
    inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0), neg_one_smul, sub_eq_add_neg]

variable [NeZero n] {β : ℝ} {U : Config n}

theorem unmarkedShift (ha : gaugeDensity β U ≠ 0) (f : Test (Slot n)) :
    slotX n (f ᵥ* overlap U) (original U) =
      slotY n (f ᵥ* ((1-overlap U)*charge)) (original U) := by
  apply LinearMap.ext
  intro a
  rw [slotX_apply, slotY_apply, annihilator ha, neg_mul_neg]

theorem markedShift (ha : gaugeDensity β U ≠ 0) (f : Test (Slot n)) :
    slotX n (f ᵥ* overlap U) (uniformMark n (original U)) =
      slotY n (f ᵥ* ((1-overlap U)*charge)) (uniformMark n (original U)) +
      slotX n (f ᵥ* (overlap U - 1)) (original U) := by
  rw [← Module.End.mul_apply, markedX, Module.End.mul_apply, unmarkedShift ha,
    ← Module.End.mul_apply, ← Module.End.mul_apply (slotY n _), markedY, LinearMap.sub_apply,
    Matrix.vecMul_vecMul, mul_assoc, charge_square, mul_neg, mul_one, neg_sub]
  abel

theorem markedFirstRow (e : Even n) (ha : gaugeDensity β U ≠ 0) (f w : Test (Slot n)) :
    let L := fockForm (reference n)
    let v := original U
    let B := f ᵥ* ((1-overlap U)*charge) ⬝ᵥ w
    L (slotX n w (slotX n (f ᵥ* overlap U) (uniformMark n v))) =
      B * L (uniformMark n v) + B * L v - L (slotX n w (slotX n f v)) := by
  have move (z : Test (Slot n)) (V : Ket (Slot n)) :
      fockForm (reference n) (slotX n w (slotY n z V)) =
      (z ⬝ᵥ w) * fockForm (reference n) V := by
    have h := DFunLike.congr_fun (slotXY w z) V
    rw [LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
      LinearMap.smul_apply, Module.End.one_apply] at h
    rw [eq_sub_of_add_eq h, map_sub, reference_creation e, sub_zero, map_smul, smul_eq_mul]
  dsimp only
  rw [markedShift ha, Matrix.vecMul_sub, Matrix.vecMul_one, map_sub, LinearMap.sub_apply,
    unmarkedShift ha, map_add, map_sub, map_add, map_sub, move, move, add_sub_assoc]

end XuGap.Sprint01
end

#print axioms XuGap.Sprint01.uniformMark
#print axioms XuGap.Sprint01.crossEven
#print axioms XuGap.Sprint01.xAcross
#print axioms XuGap.Sprint01.yAcross
#print axioms XuGap.Sprint01.unitExpansion
#print axioms XuGap.Sprint01.markedX
#print axioms XuGap.Sprint01.markedY
#print axioms XuGap.Sprint01.unmarkedShift
#print axioms XuGap.Sprint01.markedShift
#print axioms XuGap.Sprint01.markedFirstRow
