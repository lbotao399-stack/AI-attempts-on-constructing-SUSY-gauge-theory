import ChargeLimit.MinorCover

/-! The estimates respect the full linear combination of letters,
including complex phases and the subtraction in the bilinear. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Minor
open Contact
variable {N : ℕ+}
open scoped Matrix.Norms.L2Operator InnerProductSpace
open InnerProductSpace

variable {X Y : Grassmann N} {r s : ℝ}

lemma value_add (A : FieldOp N) (x y : Grassmann N) :
    value A (x+y) = value A x + value A y := by
  simp only [value,mul_add,map_add,add_div]

lemma Cover.add (hx : Cover X r) (hy : Cover Y s) : Cover (X + Y) (r+s) := by
  constructor
  intro Z d hz
  rw [mul_add,mul_add]
  refine ⟨add_nonneg (hx.along hz).nonneg (hy.along hz).nonneg,fun ha h v => ?_⟩
  rw [add_mul,add_mul,value_add]
  exact (norm_add_le _ _).trans (add_le_add ((hx.along hz).estimate ha h v)
    ((hy.along hz).estimate ha h v))

lemma Cover.smul (z : ℂ) (hx : Cover X r) : Cover (z • X) (‖z‖ * r) := by
  constructor
  intro Y d hy
  refine ⟨mul_nonneg hy.nonneg (mul_nonneg (norm_nonneg _) hx.nonneg),fun ha h v => ?_⟩
  rw [mul_smul_comm,smul_mul_assoc,value_smul,norm_mul,mul_left_comm d,
    mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left ((hx.along hy).estimate ha h v) (norm_nonneg _)

lemma Cover.neg (hx : Cover X r) : Cover (-X) r := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using hx.smul (-1)

lemma Cover.sub (hx : Cover X r) (hy : Cover Y s) : Cover (X-Y) (r+s) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Cover.zero : Cover (0 : Grassmann N) 0 := by
  simpa only [zero_smul,norm_zero,mul_one] using (Cover.one (N:=N)).smul 0

lemma Cover.sum {ι : Type} [Fintype ι] {F : ι → Grassmann N} {b : ι → ℝ}
    (h : ∀ i, Cover (F i) (b i)) : Cover (∑ i, F i) (∑ i, b i) := by
  classical
  suffices ∀ t : Finset ι, Cover (∑ i ∈ t, F i) (∑ i ∈ t, b i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Cover.zero (N:=N))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma Cover.prod {k : ℕ} {F : Fin k → Grassmann N} {b : Fin k → ℝ}
    (h : ∀ i, Cover (F i) (b i)) : Cover (List.ofFn F).prod (∏ i, b i) := by
  induction k with
  | zero => simpa using (Cover.one (N:=N))
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact (h 0).mul (ih (fun i => h i.succ))

end ChargeLimit.Minor
