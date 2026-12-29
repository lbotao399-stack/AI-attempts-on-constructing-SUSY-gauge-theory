import YM.CF.Matter.Mass

/-!
# Group averages that remove a single adjoint fermion

The center of `SU(2)` acts trivially on the adjoint, so it cannot detect a single
color-charged letter. Two finite sets of group elements replace it.

* `halfTurn a` sends the basis vector `a` of the matter space to its negative.
* `tetra` lists four elements whose adjoint matrices are the identity and the three
  half-turns about orthogonal axes. They add to zero, so averaging over `tetra` removes
  every operator that carries one adjoint index.
-/

set_option autoImplicit false
noncomputable section
namespace YM.CF.SU
open Matrix
open scoped Matrix Kronecker BigOperators

private lemma row_unit (a b : ℂ) (h : a*star a+b*star b=1) :
    (!![a,b;-star b,star a] : Matrix (Fin 2) (Fin 2) ℂ)*star !![a,b;-star b,star a]=1 := by
  have h' : star b*b+star a*a=1 := by rw [mul_comm,mul_comm (star a),add_comm]; exact h
  have hs : star (!![a,b;-star b,star a] : Matrix (Fin 2) (Fin 2) ℂ)= !![star a,-b;star b,a] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  rw [hs,Matrix.mul_fin_two,Matrix.one_fin_two]
  congr 1; ext i j; fin_cases i <;> fin_cases j
  · exact h
  · change a*(-b)+b*a=0; ring
  · change -star b*star a+star a*star b=0; ring
  · change -star b*(-b)+star a*a=1; rw [neg_mul_neg]; exact h'

/-- A unitary `2 × 2` matrix of determinant one, given by its first row `(a,b)`. -/
def unitaryRow (a b : ℂ) (h : a*star a+b*star b=1) : E :=
  ⟨⟨!![a,b;-star b,star a],Matrix.mem_unitaryGroup_iff.mpr (row_unit a b h)⟩,by
    change Matrix.det _ = 1; rw [Matrix.det_fin_two_of]; linear_combination h⟩

lemma row_fund (a b : ℂ) (h) : fund (unitaryRow a b h) = !![a,b;-star b,star a] := rfl

/-- The identity and three half-turns. -/
def tetra : Fin 4 → E := ![1,unitaryRow Complex.I 0 (by simp),unitaryRow 0 1 (by simp),unitaryRow 0 Complex.I (by simp)]
lemma tetra_zero : tetra 0=1 := rfl

lemma each_tetra_sum : ∑ k, each (fund (tetra k)) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [tetra,cons_val_zero,cons_val_one,cons_val,row_fund,fund_one,each_one]
  ext i j; fin_cases i <;> fin_cases j <;> simp [each,Matrix.one_apply] <;> norm_num

lemma tetra_sum : ∑ k, (matter (tetra k)).val = 0 := by
  simp only [matter_matrix,triple]
  have h : ∀ x y : Slot, (∑ k, (1:Op (Fin 1)) ⊗ₖ each (fund (tetra k))) x y =
      (1:Op (Fin 1)) x.1 y.1 * (∑ k, each (fund (tetra k))) x.2 y.2 := by
    intro x y; simp only [Matrix.sum_apply,kroneckerMap_apply,Finset.mul_sum]
  ext x y; rw [h,each_tetra_sum]; simp

lemma tetra_entry (i j : Slot) : ∑ k, (matter (tetra k)).val i j = 0 := by
  rw [← Matrix.sum_apply,tetra_sum]; rfl

/-- A half-turn that reverses the basis vector `a`. -/
def halfTurn (a : Slot) : E := if a.2=1 then unitaryRow 0 Complex.I (by simp) else unitaryRow Complex.I 0 (by simp)
lemma halfTurn_entry (a b : Slot) : (matter (halfTurn a)).val b a = if b=a then -1 else 0 := by
  obtain ⟨x,a⟩ := a; obtain ⟨y,b⟩ := b
  obtain rfl := Subsingleton.elim x y
  rw [matter_matrix,triple,kroneckerMap_apply,one_apply_eq,one_mul]
  unfold halfTurn
  fin_cases a <;> fin_cases b <;> simp [row_fund,each]
end YM.CF.SU
end
