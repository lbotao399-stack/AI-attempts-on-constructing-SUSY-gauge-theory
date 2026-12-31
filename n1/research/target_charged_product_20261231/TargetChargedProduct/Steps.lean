import TargetShortDistance.Running

/-! Left-to-right products of one-mark matrices, with the late steps on the right. -/

namespace TargetReconstruction.ShortTest.Charged
open MeasureTheory Filter Paper
open scoped Topology ComplexConjugate
noncomputable section

/-- The ordered product from index i up to but excluding q. -/
def steps (A : ℕ → Plane) (i q : ℕ) : Plane :=
  ((List.range' i (q-i)).map A).prod

theorem empty (A : ℕ → Plane) (i : ℕ) : steps A i i = 1 := by
  simp [steps]

theorem extend (A : ℕ → Plane) {i q : ℕ} (h : i ≤ q) :
    steps A i (q+1) = steps A i q * A q := by
  rw [steps,steps,show q+1-i = q-i+1 by omega,List.range'_concat]
  simp [Nat.add_sub_of_le h]

theorem split (A : ℕ → Plane) {i k q : ℕ} (h : i ≤ k) (l : k ≤ q) :
    steps A i q = steps A i k * steps A k q := by
  induction q, l using Nat.le_induction with
  | base => simp [empty]
  | succ q l ih => rw [extend A (h.trans l),extend A l,ih,mul_assoc]

theorem nonsingular {A : ℕ → Plane} (h : ∀ n, (A n).det ≠ 0) (i q : ℕ) :
    (steps A i q).det ≠ 0 := by
  obtain he|he := le_total i q
  · induction q, he using Nat.le_induction with
    | base => simp [empty]
    | succ q hi ih => rw [extend A hi,Matrix.det_mul]; exact mul_ne_zero ih (h q)
  simp [steps,Nat.sub_eq_zero_of_le he]

end
end TargetReconstruction.ShortTest.Charged
