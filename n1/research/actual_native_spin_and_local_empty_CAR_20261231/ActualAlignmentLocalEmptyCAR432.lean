import NativeCAR432
noncomputable section
namespace TwistedVacuum
open scoped BigOperators Matrix
variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Actual physical number operator on the original finite bit state, no new abstract Fock representation. -/
theorem actualNumberBit_diag (i:Q) :
    act true i * act false i =
      Matrix.diagonal (fun r:State Q => if r i=true then (1:ℂ) else 0) := by
  classical
  ext r s
  rw [act_mul]
  by_cases hr : r i = true
  · by_cases hrs : r=s
    · subst s
      simp [hr,act,toggle_same,toggle_twice,no_change,string_unit]
    · simp [hr,act,toggle_same,toggle_twice,no_change,Matrix.diagonal_apply_ne,hrs,Ne.symm hrs]
  · by_cases hrs : r=s
    · subst s
      simp [hr]
    · simp [hr,Matrix.diagonal_apply_ne,hrs]

def actualEmptyBit (i:Q):Mat (State Q) :=
  1-act true i * act false i

theorem actualEmptyBit_diag (i:Q):
    actualEmptyBit i = Matrix.diagonal (fun r:State Q=>if r i=false then (1:ℂ) else 0) := by
  rw [actualEmptyBit,actualNumberBit_diag]
  ext r s
  by_cases hrs:r=s
  · subst s
    cases h:r i <;> simp [h]
  · simp [Matrix.one_apply,Matrix.diagonal_apply_ne,hrs]

def actualLocalEmptyWord (D:List Q):Mat (State Q) := (D.map actualEmptyBit).prod

def actualLocalEmptyDiag (D:List Q)(r:State Q):ℂ :=
  (D.map (fun i=>if r i=false then (1:ℂ) else 0)).prod

theorem actualLocalEmptyWord_diag (D:List Q):
    actualLocalEmptyWord D = Matrix.diagonal (actualLocalEmptyDiag D) := by
  classical
  induction D with
  | nil =>
    ext r s
    by_cases h : r = s
    · subst s
      simp [actualLocalEmptyWord,actualLocalEmptyDiag]
    · simp [actualLocalEmptyWord,actualLocalEmptyDiag,Matrix.diagonal_apply_ne,h]
  | cons i D ih =>
    change actualEmptyBit i * actualLocalEmptyWord D =
      Matrix.diagonal (fun r=> (if r i=false then (1:ℂ) else 0)*actualLocalEmptyDiag D r)
    rw [actualEmptyBit_diag,ih]
    simp [Matrix.diagonal_mul_diagonal]

theorem actualLocalEmptyDiag_one (D:List Q)(r:State Q)(h:∀i∈D,r i=false):
    actualLocalEmptyDiag D r=1 := by
  induction D with
  | nil => rfl
  | cons i D ih =>
    have hi:=h i (List.mem_cons_self)
    have hD:∀j∈D,r j=false := fun j hj=>h j (List.mem_cons_of_mem _ hj)
    change (if r i=false then (1:ℂ) else 0)*actualLocalEmptyDiag D r = 1
    rw [if_pos hi, ih hD, mul_one]

theorem actualLocalEmptyDiag_zero (D:List Q)(r:State Q)(h:∃i∈D,r i=true):
    actualLocalEmptyDiag D r=0 := by
  induction D with
  | nil => simp at h
  | cons i D ih =>
    obtain ⟨j,hj,hr⟩:=h
    rcases List.mem_cons.mp hj with rfl|hj
    · simp [actualLocalEmptyDiag,hr]
    · change (if r i=false then (1:ℂ) else 0)*actualLocalEmptyDiag D r=0
      rw [ih ⟨j,hj,hr⟩,mul_zero]

end TwistedVacuum
#print axioms TwistedVacuum.actualNumberBit_diag
#print axioms TwistedVacuum.actualLocalEmptyWord_diag
#print axioms TwistedVacuum.actualLocalEmptyDiag_zero
