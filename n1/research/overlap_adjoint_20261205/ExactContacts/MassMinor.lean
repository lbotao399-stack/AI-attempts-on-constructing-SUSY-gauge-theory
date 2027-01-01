import ExactContacts.SpinMinor
import ExactContacts.SwitchDet

/-!
# Switching four rows gives exactly the square of the massive minor
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open Matrix
omit [NeZero n] in
section

variable {D : Op n}

theorem four_inj {p q : Point n} (d : p ≠ q) : Function.Injective (doubleRows p q) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [doubleRows,first_ne_second,(first_ne_second _ _).symm,
      first_inj.eq_iff,second_inj.eq_iff,d,d.symm]

theorem skew_minor {K : Op n} (s : (K * -charge)ᵀ = -(K * -charge)) (p q : Point n) :
    ((K.submatrix (doubleRows p q) (doubleRows p q)).det) = (minor K p q)^2 := by
  have a (x y : Point n) : K (second x) (second y) = K (first y) (first x) := by
    have k := congrFun (congrFun s (first y)) (second x)
    rw [Matrix.transpose_apply,Matrix.neg_apply,charge_left,charge_right,neg_inj] at k
    exact k
  have b (x y : Point n) : K (first x) (second y) = -K (first y) (second x) := by
    have k := congrFun (congrFun s (first y)) (first x)
    rw [Matrix.transpose_apply,Matrix.neg_apply,charge_left,charge_left,neg_neg] at k
    exact neg_eq_iff_eq_neg.mp k
  have c (x y : Point n) : K (second x) (first y) = -K (second y) (first x) := by
    have k := congrFun (congrFun s (second y)) (second x)
    rwa [Matrix.transpose_apply,Matrix.neg_apply,charge_right,charge_right] at k
  have t (x : Point n) : K (first x) (second x) = 0 := by linear_combination b x x / 2
  have u (x : Point n) : K (second x) (first x) = 0 := by linear_combination c x x / 2
  rw [minor,b q p,neg_mul,sub_neg_eq_add,← block_four]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [doubleRows,a,t,u,b q p,c q p]

theorem resolvent_minor {m : ℝ} {F : Op n} (r : Resolvent D F m)
    {p q : Point n} (d : p ≠ q) :
    (switched (deformed D m) (rowSet (doubleRows p q))).det =
      (minor (gram D F m) p q)^2 * (deformed D m).det := by
  have s : ((F-1) * -charge)ᵀ = -((F-1) * -charge) := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.transpose_sub,Matrix.transpose_neg,
      charge_transpose,r.antisymmetric]
    abel
  rw [switched_minor (four_inj d) r.inverse,skew_minor s]
  simp only [minor,gram_entry r (first_pos _) (first_pos _),
    gram_entry r (first_pos _) (second_pos _),gram_entry r (second_pos _) (first_pos _)]

end

end ExactContacts.Marked
