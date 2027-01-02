import ExactContacts.RowDet
import ExactContacts.VacuumSize

/-!
# A determinant difference uniform at arbitrary nullity
-/

noncomputable section
open Matrix Filter Topology
open scoped ComplexOrder ComplexConjugate
namespace ExactContacts.Marked

variable {I : Type} [Fintype I] [DecidableEq I] {D : Matrix I I ℂ}

theorem row_change (h : ∀ i, RowCap (D i)) {x : I → ℂ} (e : RowCap x) (j : I) :
    ∀ i, RowCap (D.updateRow j x i) := by
  intro i
  by_cases v : i = j
  · rw [v,Matrix.updateRow_self]; exact e
  rw [Matrix.updateRow_ne v]
  exact h i

def joined (A B : Matrix I I ℂ) (s : Finset I) : Matrix I I ℂ :=
  Matrix.of (fun i => if i ∈ s then B i else A i)

variable {A B : Matrix I I ℂ} {m : ℝ}

theorem row_telescope (u : ∀ i, RowCap (A i)) (v : ∀ i, RowCap (B i))
    (h : ∀ i, ∃ c : ℂ, ∃ x : I → ℂ, ‖c‖ ≤ m ∧ RowCap x ∧ B i = A i + c • x)
    (s : Finset I) : ‖(joined A B s).det - A.det‖ ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have t : joined A B ∅ = A := by ext i j; simp [joined]
    simp [t]
  | @insert j s b ih =>
    let T := joined A B s
    have r : ∀ i, RowCap (T i) := by
      intro i
      change RowCap (if i ∈ s then B i else A i)
      split
      · exact v _
      exact u _
    obtain ⟨c,x,l,t,w⟩ := h j
    have z : T j = A j := by change (if j ∈ s then B j else A j) = _; rw [if_neg b]
    have e : joined A B (insert j s) = T.updateRow j (T j + c • x) := by
      rw [z,←w]
      ext i k
      by_cases a : i = j
      · simp [joined,a]
      simp [Matrix.updateRow_ne a,T,joined,a]
    have k := (norm_mul_le c (T.updateRow j x).det).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (row_det (row_change r t j))).trans l)
    have z' := dist_triangle (joined A B (insert j s)).det T.det A.det
    simp only [dist_eq_norm] at z'
    refine z'.trans ?_
    rw [e,Matrix.det_updateRow_add,Matrix.det_updateRow_smul,Matrix.updateRow_eq_self,
      add_sub_cancel_left,Finset.card_insert_of_not_mem b,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm _ m]
    exact add_le_add k ih

theorem matrix_change (u : ∀ i, RowCap (A i)) (v : ∀ i, RowCap (B i))
    (h : ∀ i, ∃ c : ℂ, ∃ x : I → ℂ, ‖c‖ ≤ m ∧ RowCap x ∧ B i = A i + c • x) :
    ‖B.det - A.det‖ ≤ Fintype.card I * m := by
  have t : joined A B Finset.univ = B := by ext i j; simp [joined]
  simpa only [t,Finset.card_univ] using row_telescope u v h Finset.univ

end ExactContacts.Marked
