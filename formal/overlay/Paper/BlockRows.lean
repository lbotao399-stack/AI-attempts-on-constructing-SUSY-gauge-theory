import Paper.GluinoGap

/-! # Local block norms

Translating a field permutes sites and rotates the twelve components
at each site. Both operations preserve the square sum of the row costs. -/

namespace Paper.LowModes
open Matrix YM.CF YM.CF.Lat MeasureTheory
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Topology
attribute [local instance] opCStarAlgebra
noncomputable section

section
variable {N : ℕ+}

/-- The full spin and adjoint color block from y to x. -/
def block (A : FieldOp N) (x y : Lattice N) : Op (Fin 4 × Fin 3) :=
  of fun i j => A (x,i) (y,j)

/-- Sum of operator norms of the blocks in one row. -/
def rows (A : FieldOp N) (x : Lattice N) : ℝ := ∑ y, ‖block A x y‖

theorem block_star (A : FieldOp N) (x y : Lattice N) :
    block (star A) x y = star (block A y x) := rfl

theorem block_mul (A B : FieldOp N) (x y : Lattice N) :
    block (A*B) x y = ∑ z, block A x z * block B z y := by
  ext i j
  simp only [block,of_apply,Matrix.mul_apply,Matrix.sum_apply,Fintype.sum_prod_type]

theorem block_jump (f : Equiv.Perm (Lattice N)) (J : Lattice N → Op (Fin 4 × Fin 3))
    (x y : Lattice N) : block (jump f J) x y = if f x=y then J x else 0 := by
  ext i j
  split <;> simp_all [block,jump_apply]

theorem rows_jump (f : Equiv.Perm (Lattice N)) (J : Lattice N → Op (Fin 4 × Fin 3))
    (x : Lattice N) : rows (jump f J) x = ‖J x‖ := by
  simp [rows,block_jump,apply_ite norm]

theorem rows_pos (A : FieldOp N) (x) : 0 ≤ rows A x :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)

theorem rows_left (A : FieldOp N) (f : Equiv.Perm (Lattice N))
    (J : Lattice N → Op (Fin 4 × Fin 3)) (h : ∀ x, J x ∈ unitary _) (x) :
    rows (jump f J * A) x = rows A (f x) := by
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [block_mul,block_jump,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [CStarRing.norm_mem_unitary_mul _ (h _)]

theorem rows_right (A : FieldOp N) (f : Equiv.Perm (Lattice N))
    (J : Lattice N → Op (Fin 4 × Fin 3)) (h : ∀ x, J x ∈ unitary _) (x) :
    rows (A * jump f J) x = rows A x := by
  unfold rows
  rw [← Equiv.sum_comp f (fun y => ‖block (A * jump f J) x y‖)]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [block_mul,block_jump,f.injective.eq_iff,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rw [CStarRing.norm_mul_mem_unitary _ (h _)]
end

section
variable {N : ℕ+}
variable {A B : FieldOp N} {e l e' l' : ℝ}

/-- A pointwise and a square-sum estimate. The second parameter
does not contain an implicit power of the volume. -/
structure RowBound (A : FieldOp N) (e l : ℝ) : Prop where
  maximum : ∀ x, rows A x ≤ e
  total : ell (rows A) ≤ l

theorem RowBound.mono {f : Lattice N → ℝ} (p : ∀ x, rows A x ≤ f x)
    (h : ∀ x, f x ≤ e) (t : ell f ≤ l) : RowBound A e l :=
  ⟨fun x => (p x).trans (h x), (ell_mono (rows_pos A) p).trans t⟩

theorem RowBound.add (a : RowBound A e l) (b : RowBound B e' l') :
    RowBound (A+B) (e+e') (l+l') := by
  refine RowBound.mono (f:=fun x => rows A x + rows B x) ?_
    (fun x => add_le_add (a.maximum x) (b.maximum x))
    ((ell_add _ _).trans (add_le_add a.total b.total))
  intro x
  rw [rows,rows,rows,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun y _ => norm_add_le (block A x y) (block B x y))

theorem RowBound.neg (a : RowBound A e l) : RowBound (-A) e l := by
  have h : rows (-A) = rows A := by
    funext x
    exact Finset.sum_congr rfl (fun y _ => norm_neg (block A x y))
  exact ⟨by rw [h]; exact a.maximum,by rw [h]; exact a.total⟩

theorem RowBound.sub (a : RowBound A e l) (b : RowBound B e' l') :
    RowBound (A-B) (e+e') (l+l') := by
  rw [sub_eq_add_neg]; exact a.add b.neg

theorem RowBound.half (a : RowBound A (e+e) (l+l)) :
    RowBound ((1/2:ℝ) • A) e l := by
  have t : rows ((1/2:ℝ) • A) = fun x => 1/2 * rows A x := by
    funext x
    rw [rows,rows,Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    change ‖(1/2:ℝ) • block A x y‖ = _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
  constructor
  · rw [t]; intro x
    linarith only [a.maximum x]
  rw [t,ell_mul _ (by norm_num)]
  linarith only [a.total]

/-- A site permutation with a unitary matrix on each spin-color fiber. -/
def Transport (A : FieldOp N) : Prop :=
  ∃ (f : Equiv.Perm (Lattice N)) (J : Lattice N → Op (Fin 4 × Fin 3)),
    (∀ x, J x ∈ unitary _) ∧ A = jump f J

theorem Transport.adjoint (a : Transport A) : Transport (star A) := by
  obtain ⟨f,J,h,rfl⟩ := a
  exact ⟨f.symm,_,fun x => Unitary.star_mem (h (f.symm x)),jump_star f J⟩

theorem RowBound.left (a : RowBound A e l) (b : Transport B) : RowBound (B*A) e l := by
  obtain ⟨f,J,h,rfl⟩ := b
  have t : rows (jump f J*A) = fun x => rows A (f x) := funext (rows_left A f J h)
  constructor
  · rw [t]; exact fun x => a.maximum _
  rw [t]
  refine le_trans (le_of_eq ?_) a.total
  refine (pow_left_inj₀ (ell_nonneg _) (ell_nonneg _) two_ne_zero).mp ?_
  rw [ell_sq,ell_sq]
  exact Equiv.sum_comp f (fun x => rows A x ^ 2)

theorem RowBound.right (a : RowBound A e l) (b : Transport B) : RowBound (A*B) e l := by
  obtain ⟨f,J,h,rfl⟩ := b
  have t := funext (rows_right A f J h)
  exact ⟨by rw [t]; exact a.maximum,by rw [t]; exact a.total⟩
end

end
end Paper.LowModes
