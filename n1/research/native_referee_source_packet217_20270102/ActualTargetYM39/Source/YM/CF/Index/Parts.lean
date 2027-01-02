import YM.CF.Index.Split

/-! # The two decompositions

`v ↦ g v g*` with `w` fixed is the adjoint plus five trivial representations. `(v,w) ↦ (g v,w g*)`
is four copies of the defining representation. The embeddings are written out here. -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat Cube SU Join
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

/-- The entries of an `SU(2)` matrix. -/
lemma fund_entries (g : E) : star (fund g 0 0)=fund g 1 1 ∧ star (fund g 1 0)= -(fund g 0 1) ∧
    star (fund g 0 1)= -(fund g 1 0) ∧ star (fund g 1 1)=fund g 0 0 ∧
    fund g 0 0*fund g 1 1-fund g 0 1*fund g 1 0=1 := by
  have h := fund_adj g
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [Matrix.star_apply] using congr_fun (congr_fun h 0) 0
  · simpa [Matrix.star_apply] using congr_fun (congr_fun h 0) 1
  · simpa [Matrix.star_apply] using congr_fun (congr_fun h 1) 0
  · simpa [Matrix.star_apply] using congr_fun (congr_fun h 1) 1
  rw [← Matrix.det_fin_two]; exact fund_det g

/-- `1/√2`. -/
def hf : ℂ := rt*(1/2 : ℝ)
lemma hf_star : (starRingEnd ℂ) hf=hf := by
  unfold hf; rw [map_mul,Complex.conj_ofReal]; exact congrArg (·*_) rt_star
lemma hf_sq : hf*hf=1/2 := by unfold hf; push_cast; linear_combination rt_sq/4
lemma hf_rt : hf*rt=1 := by unfold hf; push_cast; linear_combination rt_sq/2
/-- The adjoint inside `v ↦ g v g*`. -/
def inAd : Matrix Eight Slot ℂ := Matrix.of fun x y => match x with
  | .inl (j,i) => !![0,-(hf),0; 0,0,-1; 1,0,0; 0,hf,0] (finProdFinEquiv (j,i)) y.2
  | .inr _ => 0
/-- The five trivial copies. -/
def inOne : Matrix Eight (Option Pair) ℂ := Matrix.of fun x y => match x,y with
  | .inl (j,i), none => if j=i then hf else 0
  | .inr a, some b => if a=b then 1 else 0
  | _, _ => 0
/-- The invariant antisymmetric form. -/
def eps : Op F := !![0,1;-1,0]
/-- The four copies of `F`. -/
def inF (a : Fin 2 ⊕ Fin 2) : Matrix Eight F ℂ := Matrix.of fun x y => match a,x with
  | .inl b, .inl (j,i) => if b=j ∧ i=y then 1 else 0
  | .inr b, .inr (j,i) => if b=i then eps j y else 0
  | _, _ => 0
lemma ad_iso : inAdᴴ*inAd=1 := by
  have s := hf_star
  have h := hf_sq
  ext ⟨a,i⟩ ⟨b,j⟩; fin_cases a; fin_cases b; fin_cases i <;> fin_cases j <;>
    simp [inAd,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,finProdFinEquiv,s] <;> linear_combination 2*h
lemma one_iso : inOneᴴ*inOne=1 := by
  have s := hf_star
  have h := hf_sq
  ext a b; rcases a with _|⟨a,i⟩ <;> rcases b with _|⟨b,j⟩ <;>
    simp [inOne,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two,s,Matrix.one_apply]
  · linear_combination 2*h
  fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;> simp
lemma F_iso (a) : (inF a)ᴴ*inF a=1 := by
  ext i j; rcases a with a|a <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [inF,eps,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_two]
set_option maxHeartbeats 4000000 in
lemma roll_split : inAd*inAdᴴ+inOne*inOneᴴ=1 := by
  have s := hf_star
  have h := hf_sq
  ext x y; rcases x with ⟨a,i⟩|⟨a,i⟩ <;> rcases y with ⟨b,j⟩|⟨b,j⟩ <;> fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    simp [inAd,inOne,Matrix.mul_apply,Fintype.sum_prod_type,Fin.sum_univ_succ,Fintype.sum_option,finProdFinEquiv,s,Matrix.one_apply] <;>
    first | linear_combination 2*h | linear_combination h | ring
set_option maxHeartbeats 4000000 in
lemma quad_split : ∑ a, inF a*(inF a)ᴴ=1 := by
  ext x y; rcases x with ⟨a,i⟩|⟨a,i⟩ <;> rcases y with ⟨b,j⟩|⟨b,j⟩ <;> fin_cases a <;> fin_cases i <;> fin_cases b <;> fin_cases j <;>
    simp [inF,eps,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]
end YM.CF.Index.Section
