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

variable {X Y : Grassmann N} {r s ρ : ℝ}

lemma value_add (A : FieldOp N) (x y : Grassmann N) :
    value A (x+y) = value A x + value A y := by
  simp only [value,mul_add,map_add,add_div]

lemma Cover.add (hx : Cover X r ρ) (hy : Cover Y s ρ) : Cover (X + Y) (r+s) ρ := by
  constructor
  intro A Z d hz
  rw [mul_add,mul_add]
  refine ⟨hz.price,add_nonneg (hx.along hz).nonneg (hy.along hz).nonneg,fun v => ?_⟩
  rw [add_mul,add_mul,value_add]
  exact (norm_add_le _ _).trans (add_le_add ((hx.along hz).estimate v)
    ((hy.along hz).estimate v))

lemma Cover.smul (z : ℂ) (hx : Cover X r ρ) : Cover (z • X) (‖z‖ * r) ρ := by
  constructor
  intro A Y d hy
  refine ⟨hy.price,?_,fun v => ?_⟩
  · rw [mul_left_comm d]
    exact mul_nonneg (norm_nonneg _) (hx.along hy).nonneg
  rw [mul_smul_comm,smul_mul_assoc,value_smul,norm_mul,mul_left_comm d,
    mul_assoc ‖z‖]
  exact mul_le_mul_of_nonneg_left ((hx.along hy).estimate v) (norm_nonneg _)

lemma Cover.neg (hx : Cover X r ρ) : Cover (-X) r ρ := by
  simpa only [neg_one_smul,norm_neg,norm_one,one_mul] using hx.smul (-1)

lemma Cover.sub (hx : Cover X r ρ) (hy : Cover Y s ρ) : Cover (X-Y) (r+s) ρ := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma Cover.zero : Cover (0 : Grassmann N) 0 ρ := by
  simpa only [zero_smul,norm_zero,mul_one] using (Cover.one (N:=N) (ρ:=ρ)).smul 0

lemma Cover.sum {ι : Type} [Fintype ι] {F : ι → Grassmann N} {b : ι → ℝ}
    (h : ∀ i, Cover (F i) (b i) ρ) : Cover (∑ i, F i) (∑ i, b i) ρ := by
  classical
  suffices ∀ t : Finset ι, Cover (∑ i ∈ t, F i) (∑ i ∈ t, b i) ρ from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Cover.zero (N:=N) (ρ:=ρ))
  | @insert i t hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i).add ih

lemma Cover.prod {k : ℕ} {F : Fin k → Grassmann N} {b : Fin k → ℝ}
    (h : ∀ i, Cover (F i) (b i) ρ) : Cover (List.ofFn F).prod (∏ i, b i) ρ := by
  induction k with
  | zero => simpa using (Cover.one (N:=N) (ρ:=ρ))
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact (h 0).mul (ih (fun i => h i.succ))

end ChargeLimit.Minor
