import TargetPressureFinite.ChargeCore
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Module
noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]

lemma form_even (M : Matrix n n ℂ) : form M ∈ Central n := by
  refine central_of_even ?_
  rw [subst_form]; simp
lemma form_body (M : Matrix n n ℂ) : body (form M)=0 := by
  unfold form; simp [body_gen]
lemma form_add (M K : Matrix n n ℂ) : form (M+K)=form M+form K := by
  unfold form; rw [← smul_add]; simp only [Matrix.add_apply,add_smul,Finset.sum_add_distrib]
lemma exp_add {x y : Grass n} (hx : x ∈ Central n) (hy : y ∈ Central n) (bx : body x=0) (b : body y=0) :
    grassExp (x+y)=grassExp x*grassExp y := by
  letI := rational (n:=n)
  let s : Central n := ⟨x,hx⟩; let t : Central n := ⟨y,hy⟩
  have e := IsNilpotent.exp_add_of_commute (Commute.all s t) ⟨_,central_power (x:=s) bx⟩ ⟨_,central_power (x:=t) b⟩
  have k := congrArg Subtype.val e
  have c : body (s+t).val=0 := by change body (x+y)=0; rw [map_add,bx,b,add_zero]
  exact (central_exp c).symm.trans (k.trans (congrArg₂ (·*·) (central_exp (x:=s) bx) (central_exp (x:=t) b)))
lemma exp_central {x : Grass n} (hx : x ∈ Central n) : grassExp x ∈ Central n :=
  Subalgebra.sum_mem _ fun k _ => Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hx k) _
lemma exp_extend {x : Grass n} (b : body x=0) {K : ℕ} (h : Fintype.card n+1 ≤ K) :
    ∑ k ∈ Finset.range K, (k.factorial:ℂ)⁻¹ • x^k=grassExp x := by
  refine (Finset.sum_subset (Finset.range_mono h) fun k _ hk => ?_).symm
  rw [pow_eq_zero_of_le (by simpa using hk) (power_zero b),smul_zero]
end
end Paper
