import YM.CF.Index.Parts

/-! # The embeddings intertwine the representations -/
set_option autoImplicit false
noncomputable section
namespace YM.CF.Index.Section
open Lattice Lat Cube SU Join
open scoped Matrix.Norms.L2Operator MatrixOrder Topology BigOperators Kronecker Matrix
attribute [local instance] opCStarAlgebra

lemma rt_hf : rt=2*hf := by unfold hf; push_cast; ring
lemma roll_low (g : E) (a b : Pair) : (roll g).val (.inl a) (.inl b)=star (fund g a.1 b.1)*fund g a.2 b.2 := rfl
lemma roll_top (g : E) (a b : Pair) : (roll g).val (.inr a) (.inr b)=(1 : Op Pair) a b := rfl
lemma roll_lt (g : E) (a b : Pair) : (roll g).val (.inl a) (.inr b)=0 := rfl
lemma roll_tl (g : E) (a b : Pair) : (roll g).val (.inr a) (.inl b)=0 := rfl
lemma ad_turn (g : E) : (roll g).val*inAd=inAd*(matter g).val := by
  obtain ⟨h0,h1,h2,h3,-⟩ := fund_entries g
  have h := hf_sq
  rw [matter_matrix]
  ext x ⟨b,j⟩; fin_cases b; rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  rcases x with ⟨a,i⟩|⟨a,i⟩
  · simp only [roll_low,roll_lt,zero_mul,Finset.sum_const_zero,add_zero]
    fin_cases a <;> fin_cases i <;> fin_cases j <;>
      simp only [inAd,triple,each,Fintype.sum_prod_type,Fin.sum_univ_succ,rt_hf] <;>
      simp only [finProdFinEquiv,Matrix.of_apply] <;> simp [h0,h1,h2,h3] <;>
      first
        | ring1
        | linear_combination (2*(fund g 0 0*fund g 1 0))*h
        | linear_combination (-2*(fund g 0 0*fund g 1 0))*h
        | linear_combination (2*(fund g 0 1*fund g 1 1))*h
        | linear_combination (-2*(fund g 0 1*fund g 1 1))*h
  simp [roll_top,roll_tl,inAd]
lemma one_turn (g : E) : (roll g).val*inOne=inOne*((1 : E →* UNI (Option Pair)) g).val := by
  obtain ⟨h0,h1,h2,h3,h⟩ := fund_entries g
  change _=inOne*1; rw [Matrix.mul_one]
  ext x y; rw [Matrix.mul_apply,Fintype.sum_sum_type]
  rcases x with ⟨a,i⟩|⟨a,i⟩ <;> rcases y with _|⟨b,j⟩
  · simp only [roll_low,roll_lt,zero_mul,Finset.sum_const_zero,add_zero]
    fin_cases a <;> fin_cases i <;> simp [inOne,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
      simp only [show ∀ z : ℂ, (starRingEnd ℂ) z=star z from fun _ => rfl,h0,h1,h2,h3] <;>
      first | ring1 | linear_combination hf*h
  · simp [roll_low,roll_lt,inOne]
  · simp [roll_top,roll_tl,inOne]
  simp [roll_top,roll_tl,inOne,Matrix.one_apply]
lemma F_turn (a) (g : E) : (quad g).val*inF a=inF a*(firstF g).val := by
  obtain ⟨h0,h1,h2,h3,-⟩ := fund_entries g
  change both ((1 : Op F) ⊗ₖ fund g) (cc (fund g) ⊗ₖ 1)*_=_*fund g
  ext x y; rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  rcases a with a|a <;> rcases x with ⟨c,i⟩|⟨c,i⟩ <;> fin_cases a <;> fin_cases c <;> fin_cases i <;> fin_cases y <;>
    simp [both,inF,eps,Fintype.sum_prod_type,Fin.sum_univ_two] <;>
    simp only [show ∀ z : ℂ, (starRingEnd ℂ) z=star z from fun _ => rfl,h0,h1,h2,h3,neg_neg]
end YM.CF.Index.Section
