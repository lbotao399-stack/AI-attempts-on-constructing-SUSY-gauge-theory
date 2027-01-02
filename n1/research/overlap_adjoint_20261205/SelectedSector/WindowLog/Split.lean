import WindowLog.Inactive

/-! Rows and columns meeting one inactive coordinate form a scalar summand. This property survives ordered products, even of nonsymmetric factors. -/
namespace XuGap.WindowLog
noncomputable section
open scoped BigOperators

open ActualPrincipalGramSpectral851 ActualPhysicalWindowResidual851
open Matrix Filter Topology MeasureTheory
open scoped Matrix.Norms.Operator

variable {G : Type} [Fintype G] [DecidableEq G]
    {A C H U V : Matrix G G ℝ} {O : NativeWindowRoster G}
    {M b q u : ℝ}
open Set
variable {i : G} (p : A.PosDef) (a : ∀ j, A i j = (1 : Matrix G G ℝ) i j)

def Split (A : Matrix G G ℝ) (i : G) (s : ℝ) : Prop :=
  ∀ j, A i j = s * (1 : Matrix G G ℝ) i j ∧ A j i = s * (1 : Matrix G G ℝ) i j

omit [Fintype G] in
theorem split_id (i : G) : Split (1 : Matrix G G ℝ) i 1 := by
  intro j
  simp [Matrix.one_apply,eq_comm]

theorem Split.mul (h : Split A i b) (k : Split C i q) : Split (A*C) i (b*q) := by
  intro j
  constructor
  · simp only [Matrix.mul_apply,fun y => (h y).1,Matrix.one_apply]
    simp
    rw [(k j).1,Matrix.one_apply]
    split <;> ring
  simp only [Matrix.mul_apply,fun y => (k y).2,Matrix.one_apply]
  simp
  rw [(h j).2,Matrix.one_apply]
  split <;> ring

omit [Fintype G] in
theorem Split.sub (h : Split A i b) (k : Split C i q) : Split (A-C) i (b-q) := by
  intro j
  simp only [Matrix.sub_apply,(h j).1,(k j).1,(h j).2,(k j).2,sub_mul,and_self]

omit [Fintype G] in
theorem Split.neg (h : Split A i b) : Split (-A) i (-b) := by
  intro j
  simp only [Matrix.neg_apply,(h j).1,(h j).2,neg_mul,and_self]

theorem Split.powers (h : Split A i 0) (n : ℕ) : Split (A^(n+1)) i 0 := by
  induction n with
  | zero => simpa using h
  | succ n ih => rw [pow_succ]; simpa only [mul_zero] using ih.mul h

include p a in
omit [Fintype G] in
theorem original : Split A i 1 := by
  intro j
  rw [reflect p.1 i j,a,one_mul]
  exact ⟨rfl,rfl⟩

include p a in
omit [Fintype G] in
theorem split_columns (O : NativeWindowRoster G) (hu : 0 ≤ u) :
    Split (actualRtilde A O u) i (1+u)⁻¹ :=
  fun j => ⟨assembled_row p a O hu j,assembled_col p a O hu j⟩

include p a in
omit [Fintype G] in
theorem split_covariance (O : NativeWindowRoster G) :
    Split (actualSymCovariance A O) i 1 := by
  have k := split_columns p a O (le_refl 0)
  intro j
  simp only [actualSymCovariance,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.transpose_apply,
    (k j).1,(k j).2]
  constructor <;> ring

include p a in
theorem split_defect (O : NativeWindowRoster G) (hu : 0 ≤ u) :
    Split (actualDefect A O u) i 0 := by
  have t : Split (A+u • (1 : Matrix G G ℝ)) i (1+u) := by
    have h := original p a
    intro j
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,(h j).1,(h j).2,
      add_mul,show (1 : Matrix G G ℝ) j i = (1 : Matrix G G ℝ) i j by simp [Matrix.one_apply,eq_comm],and_self]
  simpa only [actualDefect,mul_inv_cancel₀ (by positivity : 1+u ≠ 0),sub_self] using
    (t.mul (split_columns p a O hu)).sub (split_id i)

end
end XuGap.WindowLog
#print axioms XuGap.WindowLog.Split
#print axioms XuGap.WindowLog.split_id
#print axioms XuGap.WindowLog.Split.mul
#print axioms XuGap.WindowLog.Split.sub
#print axioms XuGap.WindowLog.Split.neg
#print axioms XuGap.WindowLog.Split.powers
#print axioms XuGap.WindowLog.original
#print axioms XuGap.WindowLog.split_columns
#print axioms XuGap.WindowLog.split_covariance
#print axioms XuGap.WindowLog.split_defect
