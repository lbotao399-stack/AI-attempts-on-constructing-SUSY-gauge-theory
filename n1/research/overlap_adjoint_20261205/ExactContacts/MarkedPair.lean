import ExactContacts.SpinBlock

/-!
# The signed four-row formula

One minus sign is the exchange of two positive-chirality rows.
The other is the reversed order of the spin doublet in the charge
matrix. Distinct site-colour labels remove the two cross contacts.
-/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ}

open scoped ComplexOrder
variable {D F : Op n} {m : ℝ}

def mark (p : Point n) : Bra (Slot n) := slot (second p) * slot (first p) - 1

theorem reverse_column (h : Resolvent D F m) (i j : Slot n) :
    (F * -charge : Op n) i j = -(F * -charge : Op n) j i :=
  congrFun (congrFun h.antisymmetric j) i

theorem equal_diag (h : Resolvent D F m) (p : Point n) :
    gram D F m (first p) (first p) = gram D F m (second p) (second p) := by
  have t := reverse_column h (first p) (second p)
  rw [charge_right,charge_left,neg_neg] at t
  rw [gram_entry h (first_pos p) (first_pos p),gram_entry h (second_pos p) (second_pos p),
    Matrix.sub_apply,Matrix.sub_apply,Matrix.one_apply_eq,Matrix.one_apply_eq,t]

theorem off_diag (h : Resolvent D F m) (p : Point n) :
    gram D F m (first p) (second p) = 0 := by
  have t := reverse_column h (first p) (first p)
  rw [charge_left,neg_neg] at t
  rw [gram_entry h (first_pos p) (second_pos p),Matrix.sub_apply,Matrix.one_apply,
    if_neg (first_ne_second p p),sub_zero]
  linear_combination -t / 2

def minor (A : Op n) (p q : Point n) : ℂ :=
  A (first p) (first p) * A (first q) (first q) -
    A (first q) (first p) * A (first p) (first q) -
    A (first q) (second p) * A (second p) (first q)

theorem minor_nonneg (h : Resolvent D F m) (u : 0 ≤ m) (v : m ≤ 1) (p q : Point n) :
    0 ≤ minor (gram D F m) p q :=
  two_columns (gram_nonneg _ _ u v) _ _ _ (equal_diag h p) (off_diag h p)

variable [NeZero n]

theorem formula (h : Resolvent D F m) {p q : Point n} (d : p ≠ q) :
    gaussian (charge * deformed D m) (mark p * mark q) =
      minor (gram D F m) p q * gaussian (charge * deformed D m) 1 := by
  rw [mark,mark,subtracted h.skew h.propagator,reverse_column h (second q) (second p),
    reverse_column h (second q) (first p),charge_left,minor]
  simp only [charge_right,gram_entry h (first_pos _) (second_pos _),
    gram_entry h (second_pos _) (first_pos _),gram_entry h (first_pos _) (first_pos _),
    Matrix.sub_apply,Matrix.one_apply,if_true,if_neg (first_ne_second _ _),
    if_neg (Ne.symm (first_ne_second _ _)),if_neg (first_inj.ne d),if_neg (first_inj.ne d.symm)]
  ring

theorem positive_pair (h : Resolvent D F m) (u : 0 ≤ m) (v : m ≤ 1)
    (a : 0 ≤ gaussian (charge * deformed D m) 1) {p q : Point n} (d : p ≠ q) :
    0 ≤ gaussian (charge * deformed D m) (mark p * mark q) := by
  rw [formula h d]
  exact mul_nonneg (minor_nonneg h u v p q) a

theorem unit_pair (h : Resolvent D F 0) {p q : Point n} (d : p ≠ q) :
    gaussian (charge * deformed D 0) (mark p * mark q) = 0 := by
  rw [formula h d]
  simp [minor,gram]

end ExactContacts.Marked
