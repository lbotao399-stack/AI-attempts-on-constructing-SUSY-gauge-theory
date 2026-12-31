import TensorJets.Brackets

/-! # Filtration, SU(2) invariance and index counts -/

noncomputable section
namespace TensorJets
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open LatticeDag TotalJets
variable {i j k l r a b : Fin 4} {ds : List (Fin 4)} {m t : ℕ}
variable {V W : Label}
open LatticeGap.Smooth
variable {Φ : Smooth} {x y : R4} {c : Fin 3}
variable {w v : R4 → Fin 3 → ℂ}

/-! Control of noncommutative raw degrees under the pullback variations. -/

theorem factor_cases {f : Factor → Prop}
    (F : ∀ ρ σ c, f (.curv [] ρ σ,c))
    (G : ∀ α c, f (.gluino [] α,c))
    (D : ∀ μ p, f p → f (prolong μ p))
    (p : Factor) : f p := by
  obtain ⟨_ | _, c⟩ := p
  · rename_i ds ρ σ
    induction ds with
    | nil => exact F _ _ _
    | cons μ ds ih => exact D μ _ ih
  rename_i ds α
  induction ds with
  | nil => exact G _ _
  | cons μ ds ih => exact D μ _ ih

theorem basic_cost (p : Factor) : FreeAlgebra.ι ℂ p ∈ rawDim p.1.weight := by
  apply Submodule.subset_span
  exact ⟨[p],by simp,by simp [wordWeight],by simp [word]⟩

theorem append_cost (h : P ∈ rawDim n) (l : List Factor) :
    P * word l ∈ rawDim (n + wordWeight l) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r,hr,hw,rfl⟩ := h
    apply Submodule.subset_span
    exact ⟨r++l,by simp [hr],by simp [wordWeight] at *; omega,by simp [word]⟩
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | smul c _ _ a => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c a

theorem slide_cost (i j : Fin 4) (p : Factor) :
    slide i j (FreeAlgebra.ι ℂ p) ∈ rawDim p.1.weight := by
  induction p using factor_cases with
  | F ρ σ c =>
    rw [slide_curv]
    apply add_mem
    · split
      · exact basic_cost (.curv [] j σ,c)
      exact zero_mem _
    split
    · exact basic_cost (.curv [] ρ j,c)
    exact zero_mem _
  | G α c => rw [slide_spin]; exact zero_mem _
  | D k p h =>
    rw [← total_generator,slide_total,prolong_weight]
    apply add_mem (total_raw _ h)
    split
    · exact total_raw _ (basic_cost _)
    exact zero_mem _

theorem bend_cost (i : Fin 4) (p : Factor) :
    bend i (FreeAlgebra.ι ℂ p) ∈ rawDim (p.1.weight-2) := by
  induction p using factor_cases with
  | F ρ σ c => rw [bend_curv]; exact zero_mem _
  | G α c => rw [bend_spin]; exact zero_mem _
  | D k p h =>
    rw [← total_generator,bend_total,prolong_weight,Nat.add_sub_cancel]
    apply add_mem
    · have g := total_raw k h
      rw [Nat.sub_add_cancel (by have := factor_price p; omega)] at g
      exact g
    split
    · exact slide_cost _ _ _
    exact zero_mem _

theorem slide_word (i j : Fin 4) (l : List Factor) :
    slide i j (word l) ∈ rawDim (wordWeight l) := by
  induction l with
  | nil => rw [word_nil,slide,extend_one]; exact zero_mem _
  | cons p l ih =>
    rw [word_cons,slide_mul,cons_price]
    exact add_mem (append_cost (slide_cost _ _ _) l) (prepend_raw p ih)

theorem bend_word (i : Fin 4) (l : List Factor) :
    bend i (word l) ∈ rawDim (wordWeight l - 2) := by
  induction l with
  | nil => rw [word_nil,bend,extend_one]; exact zero_mem _
  | cons p l ih =>
    rw [word_cons,bend_mul,cons_price]
    apply add_mem
    · apply rawDim_mono _ (append_cost (bend_cost i p) l)
      have := factor_price p
      omega
    by_cases h : l = []
    · rw [h,word_nil,bend,extend_one,mul_zero]
      exact zero_mem _
    have hw := nonempty_price h
    rw [Nat.add_sub_assoc (by omega : 2 ≤ wordWeight l)]
    exact prepend_raw p ih

theorem slide_raw (i j : Fin 4) (h : P ∈ rawDim n) :
    slide i j P ∈ rawDim n := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,-,hw,rfl⟩ := h
    exact rawDim_mono hw (slide_word i j l)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

theorem bend_raw (i : Fin 4) (h : P ∈ rawDim n) :
    bend i P ∈ rawDim (n-2) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,-,hw,rfl⟩ := h
    exact rawDim_mono (Nat.sub_le_sub_right hw 2) (bend_word i l)
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul c _ _ a => rw [map_smul]; exact Submodule.smul_mem _ c a

/-! Covariance under the full color rotations. -/

theorem slide_turn (i j : Fin 4) (u : SU2) (P : Raw) :
    slide i j (turn u P) = turn u (slide i j P) := by
  induction P using jet_induction with
  | F ρ σ c =>
    simp only [turn_ι,map_sum,map_smul,slot_rule,map_add,smul_add,Finset.sum_add_distrib,
      Finset.smul_sum]
    simp only [smul_comm (delta _ _) _]
  | G α c => simp only [turn_ι,map_sum,map_smul,slide_spin,smul_zero,Finset.sum_const_zero,map_zero]
  | D k P h =>
    simp only [← total_turn,shift_rule,map_add,map_smul,h]
  | C c => simp only [AlgHom.commutes,slide,extend_scalar,map_zero]
  | M P Q h g => simp only [slide_mul,map_add,map_mul,h,g]
  | A P Q h g => simp only [map_add,h,g]

theorem bend_turn (i : Fin 4) (u : SU2) (P : Raw) :
    bend i (turn u P) = turn u (bend i P) := by
  induction P using jet_induction with
  | F ρ σ c => simp only [turn_ι,map_sum,map_smul,bend_curv,smul_zero,Finset.sum_const_zero,map_zero]
  | G α c => simp only [turn_ι,map_sum,map_smul,bend_spin,smul_zero,Finset.sum_const_zero,map_zero]
  | D k P h =>
    rw [← total_turn,bend_total,bend_total,map_add,h,total_turn]
    split <;> simp [slide_turn]
  | C c => simp only [AlgHom.commutes,bend,extend_scalar,map_zero]
  | M P Q h g => simp only [bend_mul,map_add,map_mul,h,g]
  | A P Q h g => simp only [map_add,h,g]

theorem slide_poly (i j : Fin 4) (h : P ∈ polyDim n) :
    slide i j P ∈ polyDim n :=
  ⟨slide_raw i j h.1, fun u => by rw [← slide_turn,h.2]⟩

theorem bend_poly (i : Fin 4) (h : P ∈ polyDim n) :
    bend i P ∈ polyDim (n-2) :=
  ⟨bend_raw i h.1, fun u => by rw [← bend_turn,h.2]⟩

/-! Spacetime index counts on individual words and their relation to engineering dimension. -/

def indices : Factor → List (Fin 4)
  | (.curv ds ρ σ,_) => ds ++ [ρ,σ]
  | (.gluino ds _,_) => ds

def hits (i : Fin 4) (p : Factor) : ℕ := (indices p).count i

def tally (i : Fin 4) (l : List Factor) : ℕ := (l.map (hits i)).sum

theorem hits_prolong (i k : Fin 4) (p : Factor) :
    hits i (prolong k p) = hits i p + if k = i then 1 else 0 := by
  obtain ⟨_ | _, c⟩ := p <;> simp [hits,prolong,indices,Letter.der,List.count_cons]

theorem hits_all (ds : List (Fin 4)) : (∑ i, ds.count i) = ds.length := by
  induction ds with
  | nil => simp
  | cons k ds ih =>
    simp only [List.count_cons,beq_iff_eq,Finset.sum_add_distrib,ih,List.length_cons]
    simp

theorem hits_price (p : Factor) : 2 * (∑ i, hits i p) + 3 * count p = p.1.weight := by
  unfold hits
  rw [hits_all]
  obtain ⟨_ | _, c⟩ := p <;> simp [indices,count_curv,count_gluino,Letter.weight] <;> omega

theorem tally_cons (i : Fin 4) (p : Factor) (l : List Factor) :
    tally i (p :: l) = hits i p + tally i l := by simp [tally]

theorem tally_price (l : List Factor) :
    2 * (∑ i, tally i l) + 3 * species l = wordWeight l := by
  induction l with
  | nil => simp [tally,species,wordWeight]
  | cons p l ih =>
    simp only [tally_cons,Finset.sum_add_distrib,species_cons,cons_price]
    have := hits_price p
    omega

theorem tally_le (i : Fin 4) (l : List Factor) : tally i l ≤ wordWeight l := by
  have e : tally i l ≤ ∑ j, tally j l :=
    Finset.single_le_sum (f := fun j => tally j l) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have := tally_price l
  omega

theorem hits_eigen (i : Fin 4) (p : Factor) :
    slide i i (FreeAlgebra.ι ℂ p) = (hits i p:ℂ) • FreeAlgebra.ι ℂ p := by
  induction p using factor_cases with
  | F ρ σ c =>
    rw [slide_curv]
    by_cases hr : ρ = i <;> by_cases hs : σ = i <;>
      simp [hits,indices,List.count_cons,hr,hs,add_smul,two_smul]
  | G α c => simp [slide_spin,hits,indices]
  | D k p h =>
    rw [← total_generator,slide_total,h,map_smul,hits_prolong,Nat.cast_add,add_smul]
    split
    · subst k
      simp
    simp

theorem tally_eigen (i : Fin 4) (l : List Factor) :
    slide i i (word l) = (tally i l:ℂ) • word l := by
  induction l with
  | nil => simp [word_nil,slide,extend_one,tally]
  | cons p l ih =>
    rw [word_cons,slide_mul,hits_eigen,ih,tally_cons,Nat.cast_add,add_smul,
      mul_smul_comm,smul_mul_assoc]

/-! A polynomial certificate for the nonnegative counts and the top-degree identity. -/

def shifted {A : Type} [AddCommGroup A] [Module ℂ A] (N : Module.End ℂ A) :=
  N + LinearMap.id

theorem shifted_apply {A : Type} [AddCommGroup A] [Module ℂ A] (N : Module.End ℂ A)
    (X : A) : shifted N X = N X + X := rfl

theorem sift_slide (i : Fin 4) (h : P ∈ rawDim n) :
    sift (shifted (slide i i)) (n+1) P = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,-,hw,rfl⟩ := h
    apply sift_eigen (m := tally i l + 1)
    · rw [shifted_apply,tally_eigen,Nat.cast_add,Nat.cast_one,add_smul,one_smul]
    · omega
    have := tally_le i l
    omega
  | zero => rw [map_zero]
  | add _ _ _ _ a b => rw [map_add,a,b,add_zero]
  | smul c _ _ a => rw [map_smul,a,smul_zero]

theorem sift_negative {A : Type} [AddCommGroup A] [Module ℂ A]
    (N : Module.End ℂ A) (c : ℝ) (hc : 0 < c) (X : A)
    (h : N X + (c:ℂ) • X = 0) (n : ℕ)
    (a : sift (shifted N) n X = 0) : X = 0 := by
  induction n with
  | zero => exact a
  | succ n ih =>
    have g : shifted N X = (1 - (c:ℂ)) • X := by
      rw [shifted_apply,eq_neg_of_add_eq_zero_left h,sub_smul,one_smul]
      abel
    have u : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have v : (n:ℂ)+(c:ℂ) ≠ 0 := by
      exact_mod_cast ne_of_gt (by positivity : 0 < (n:ℝ)+c)
    rw [sift_step,g,map_smul] at a
    have e := congrArg (fun z : A => ((n:ℂ)+1) • z) a
    simp only [smul_sub,smul_inv_smul₀ u,smul_zero,← sub_smul] at e
    rw [show (n:ℂ)+1-(1-c) = n+c by ring] at e
    exact ih ((smul_eq_zero.mp e).resolve_left v)

theorem balance_word (l : List Factor) :
    (∑ i, slide i i (word l)) + (3/2:ℂ) • number (word l) =
      ((wordWeight l:ℂ)/2) • word l := by
  simp only [tally_eigen,← Finset.sum_smul,← Nat.cast_sum,number_word,smul_smul,← add_smul]
  congr 1
  rw [← tally_price]
  push_cast
  ring

theorem balance_raw (h : P ∈ rawDim n) :
    (∑ i, slide i i P) + (3/2:ℂ) • number P - ((n:ℂ)/2) • P ∈ rawDim (n-1) := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,hw,rfl⟩ := h
    rw [balance_word,← sub_smul]
    rcases hw.eq_or_lt with e|e
    · rw [e,sub_self,zero_smul]
      exact zero_mem _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨l,hl,by omega,rfl⟩
  | zero => simp
  | add _ _ _ _ x y =>
    simp only [map_add,Finset.sum_add_distrib,smul_add]
    convert add_mem x y using 1
    abel
  | smul c _ _ h =>
    simp only [map_smul,← Finset.smul_sum]
    convert Submodule.smul_mem _ c h using 1
    module

theorem balance_poly (h : P ∈ polyDim n) :
    (∑ i, slide i i P) + (3/2:ℂ) • number P - ((n:ℂ)/2) • P ∈ polyDim (n-1) := by
  refine ⟨balance_raw h.1,fun u => ?_⟩
  simp only [map_sub,map_add,map_smul,map_sum,← slide_turn,h.2,(number_poly h).2 u]

#print axioms TensorJets.factor_cases
#print axioms TensorJets.basic_cost
#print axioms TensorJets.append_cost
#print axioms TensorJets.slide_cost
#print axioms TensorJets.bend_cost
#print axioms TensorJets.slide_word
#print axioms TensorJets.bend_word
#print axioms TensorJets.slide_raw
#print axioms TensorJets.bend_raw
#print axioms TensorJets.slide_turn
#print axioms TensorJets.bend_turn
#print axioms TensorJets.slide_poly
#print axioms TensorJets.bend_poly
#print axioms TensorJets.indices
#print axioms TensorJets.hits
#print axioms TensorJets.tally
#print axioms TensorJets.hits_prolong
#print axioms TensorJets.hits_all
#print axioms TensorJets.hits_price
#print axioms TensorJets.tally_cons
#print axioms TensorJets.tally_price
#print axioms TensorJets.tally_le
#print axioms TensorJets.hits_eigen
#print axioms TensorJets.tally_eigen
#print axioms TensorJets.shifted
#print axioms TensorJets.shifted_apply
#print axioms TensorJets.sift_slide
#print axioms TensorJets.sift_negative
#print axioms TensorJets.balance_word
#print axioms TensorJets.balance_raw
#print axioms TensorJets.balance_poly

end TensorJets
end
