import YM.CF.Support.Sale
namespace Paper
open YM YM.CF YM.CF.Branch Finset
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator BigOperators
attribute [local instance] opCStarAlgebra
noncomputable section
variable {I Y D G:Type*}[Fintype I][DecidableEq I][Fintype Y][DecidableEq Y][TopologicalSpace D]
lemma actualPortWeightedTail432 (a C:ℝ)(ha:0≤a)(d:I→ℕ)(f:I→ℝ)(hf:∀ i,0≤f i)(h:∑ i:I,Real.exp (a*(d i:ℝ))*f i≤C)(R:ℕ):
  ∑ i∈(univ.filter fun i=>R≤d i),f i≤Real.exp (-a*(R:ℝ))*C:=by
 classical
 let S:=univ.filter fun i:I=>R≤d i
 have hS:Real.exp (a*(R:ℝ))*(∑ i∈S,f i)≤C:=by
  rw [mul_sum]
  calc
   _≤∑ i∈S,Real.exp (a*(d i:ℝ))*f i:=by
     apply sum_le_sum;intro i hi
     have hd:(R:ℝ)≤(d i:ℝ):=by exact_mod_cast (mem_filter.mp hi).2
     exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd ha)) (hf i)
   _≤∑ i:I,Real.exp (a*(d i:ℝ))*f i:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _=>mul_nonneg (Real.exp_pos _).le (hf i))
   _≤C:=h
 have ht:=mul_le_mul_of_nonneg_left hS (Real.exp_pos (-a*(R:ℝ))).le
 rw [←mul_assoc,←Real.exp_add,show -a*(R:ℝ)+a*(R:ℝ)=0 by ring,Real.exp_zero,one_mul] at ht
 exact ht
variable {b:Stage Y I D G}{s t:Tag b}{a C:ℝ}{A:Raw D I}
lemma actualPortRootedWeightedRowsCols432 (h:RootedK s t a C A)(ha:0≤a):
 ∃ F:Seal Y→Raw D I,∃ w:Seal Y→Toll I,
 (∀ S,Ticket s t S (w S) (F S)) ∧ Ledger a w C ∧ (∀ x,A x=∑ S,F S x) ∧
 (∀ x i j,Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))*‖A x i j‖≤saleM a w i j) ∧
 (∀ x i,∑ j:I,Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))*‖A x i j‖≤C) ∧
 (∀ x j,∑ i:I,Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))*‖A x i j‖≤C) ∧
 (∀ x i R,∑ j∈(univ.filter fun j=>R≤b.F.span (b.home i) (b.home j)),‖A x i j‖≤Real.exp (-a*(R:ℝ))*C) ∧
 (∀ x j R,∑ i∈(univ.filter fun i=>R≤b.F.span (b.home i) (b.home j)),‖A x i j‖≤Real.exp (-a*(R:ℝ))*C):=by
 classical
 obtain ⟨F,w,hT,hL,hF⟩:=h
 have he(x:D)(i j:I):Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))*‖A x i j‖≤saleM a w i j:=by
  rw [hF x,Matrix.sum_apply]
  let r:=Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))
  calc
   r*‖∑ S:Seal Y,F S x i j‖≤r*(∑ S:Seal Y,‖F S x i j‖):=mul_le_mul_of_nonneg_left (norm_sum_le ..) (Real.exp_pos _).le
   _=∑ S:Seal Y,r*‖F S x i j‖:=mul_sum ..
   _≤saleM a w i j:=by
    unfold saleM
    apply sum_le_sum
    intro S _
    let E:=(hT S).expo i j
    by_cases hz:w S i j=0
    · have hb:=E.bounded x
      change ‖F S x i j‖≤w S i j at hb
      rw [hz] at hb
      have hn:=le_antisymm hb (norm_nonneg _)
      rw [hn,hz,mul_zero,mul_zero]
    · obtain ⟨hg,hi,hj⟩:=E.triggered hz
      have hd:(b.F.span (b.home i) (b.home j):ℝ)≤(S.card:ℝ):=by exact_mod_cast (hg.lim _ hi _ hj).le
      have hr:r≤rent a S:=Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hd ha)
      exact mul_le_mul hr (E.bounded x) (norm_nonneg _) (rent_pos _ _).le
 have hrow(x:D)(i:I):∑ j:I,Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))*‖A x i j‖≤C:=(sum_le_sum fun j _=>he x i j).trans (hL.rows i)
 have hcol(x:D)(j:I):∑ i:I,Real.exp (a*(b.F.span (b.home i) (b.home j):ℝ))*‖A x i j‖≤C:=(sum_le_sum fun i _=>he x i j).trans (hL.cols j)
 refine ⟨F,w,hT,hL,hF,he,hrow,hcol,?_,?_⟩
 · intro x i R
   exact actualPortWeightedTail432 a C ha (fun j=>b.F.span (b.home i) (b.home j)) (fun j=>‖A x i j‖) (fun _=>norm_nonneg _) (hrow x i) R
 · intro x j R
   exact actualPortWeightedTail432 a C ha (fun i=>b.F.span (b.home i) (b.home j)) (fun i=>‖A x i j‖) (fun _=>norm_nonneg _) (hcol x j) R
end
end Paper
#print axioms Paper.actualPortWeightedTail432
#print axioms Paper.actualPortRootedWeightedRowsCols432
