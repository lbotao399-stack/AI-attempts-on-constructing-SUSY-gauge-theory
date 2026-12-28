import XuGap.ActualU2PfaffianCongruence
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Tactic.FinCases
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
namespace XuGap.ActualU2PairPfStandard
noncomputable section
open scoped Matrix BigOperators
open Equiv Equiv.Perm
variable {r:ℕ}
abbrev PairIndex (r:ℕ) := Fin r×Fin 2

def pairMatrix (b:Fin r→ℂ) : Matrix (PairIndex r) (PairIndex r) ℂ :=
  fun i j => if i.1=j.1 then
    if i.2=0 ∧ j.2=1 then b i.1 else if i.2=1 ∧ j.2=0 then -b i.1 else 0
    else 0

/-- A permutation mapping entire prescribed pairs to prescribed pairs has a
base permutation and one internal two-slot permutation per pair. -/
theorem pair_perm_factor (π:Equiv.Perm (PairIndex r))
    (h:∀ j:Fin r,(π (j,0)).1=(π (j,1)).1) :
    ∃ σ : Equiv.Perm (Fin r), ∃ τ : Fin r→Equiv.Perm (Fin 2),
      π=prodCongrLeft (fun _ : Fin 2=>σ)*prodCongrRight τ := by
  classical
  let q : Fin r→Fin r := fun j=>(π (j,0)).1
  have hq (j:Fin r) (k:Fin 2) : (π (j,k)).1=q j := by
    fin_cases k
    · rfl
    · exact (h j).symm
  let t : Fin r→Fin 2→Fin 2 := fun j k=>(π (j,k)).2
  have ht (j:Fin r) : Function.Injective (t j) := by
    intro a b hab
    have hh : π (j,a)=π (j,b) := Prod.ext ((hq j a).trans (hq j b).symm) hab
    exact congrArg Prod.snd (π.injective hh)
  let τ : Fin r→Equiv.Perm (Fin 2) := fun j=>Equiv.ofBijective (t j) ((Finite.injective_iff_bijective).mp (ht j))
  have hqinj : Function.Injective q := by
    intro j j' hj
    obtain ⟨k,hk⟩ := (τ j').surjective (t j 0)
    have hh : π (j,0)=π (j',k) := Prod.ext (hj.trans (hq j' k).symm) (hk.symm)
    exact congrArg Prod.fst (π.injective hh)
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective q (Finite.injective_iff_bijective.mp hqinj)
  refine ⟨σ,τ,?_⟩
  apply Equiv.ext
  intro p
  exact Prod.ext (hq p.1 p.2) rfl

theorem sign_pair_factor (σ:Equiv.Perm (Fin r)) (τ:Fin r→Equiv.Perm (Fin 2)) :
    sign (prodCongrLeft (fun _ : Fin 2=>σ)*prodCongrRight τ)=∏ j, sign (τ j) := by
  rw [map_mul,sign_prodCongrLeft,sign_prodCongrRight]
  simp [Fin.prod_univ_two,Int.units_mul_self]

theorem pair_matrix_permuted_entry (b:Fin r→ℂ) (σ:Equiv.Perm (Fin r)) (τ:Fin r→Equiv.Perm (Fin 2)) (j:Fin r) :
    pairMatrix b ((prodCongrLeft (fun _:Fin 2=>σ)*prodCongrRight τ) (j,0))
      ((prodCongrLeft (fun _:Fin 2=>σ)*prodCongrRight τ) (j,1))=
      ((sign (τ j):ℤ):ℂ)*b (σ j) := by
  have ht : (τ j) 0 ≠ (τ j) 1 := (τ j).injective.ne (by decide)
  have two (a:Fin 2) : a=0 ∨ a=1 := by fin_cases a <;> simp
  have hτ : τ j=1 ∨ τ j=Equiv.swap 0 1 := by
    have h0 := two ((τ j) 0)
    rcases h0 with h0|h0
    · left
      have h1 :(τ j) 1=1 := by
        have hn : (τ j) 1≠0 := by intro he; exact ht (h0.trans he.symm)
        exact (two ((τ j) 1)).resolve_left hn
      ext k
      fin_cases k <;> simp [h0,h1]
    · right
      have h1 :(τ j) 1=0 := by
        have hn : (τ j) 1≠1 := by intro he; exact ht (h0.trans he.symm)
        exact (two ((τ j) 1)).resolve_right hn
      ext k
      fin_cases k <;> simp [h0,h1]
  change pairMatrix b (σ j,(τ j) 0) (σ j,(τ j) 1)=_
  rcases hτ with hh|hh <;> simp [pairMatrix,hh,sign_swap,show (0:Fin 2)≠1 by decide]

theorem pair_term (b:Fin r→ℂ) (π:Equiv.Perm (PairIndex r)) :
    ((sign π:ℤ):ℂ) * ∏ j, pairMatrix b (π (j,0)) (π (j,1)) =
    if (∀ j:Fin r,(π (j,0)).1=(π (j,1)).1) then ∏ j,b j else 0 := by
  classical
  split_ifs with h
  · obtain ⟨σ,τ,hπ⟩ := pair_perm_factor π h
    rw [hπ,sign_pair_factor]
    simp_rw [pair_matrix_permuted_entry]
    push_cast
    rw [Finset.prod_mul_distrib,←mul_assoc,←Finset.prod_mul_distrib]
    have hsq (j:Fin r) : (((sign (τ j):ℤ):ℂ))*(((sign (τ j):ℤ):ℂ))=1 := by
      have hi : ((sign (τ j):ℤ)*(sign (τ j):ℤ))=1 := by rw [←Units.val_mul,Int.units_mul_self]; rfl
      exact_mod_cast hi
    simp_rw [hsq,Finset.prod_const_one,one_mul]
    exact Fintype.prod_equiv σ (fun j=>b (σ j)) b (fun _=>rfl)
  · push_neg at h
    obtain ⟨j,hj⟩:=h
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [pairMatrix,hj]),mul_zero]

open ActualFiniteSU2OverlapU01 ActualU2PfaffianCongruence

theorem standard_pf_positive (b:Fin r→ℂ) (hb:0<(∏ j,b j).re) :
    0<(pfaffianOrdered (r*2) (Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b))).re := by
  classical
  rw [actual_pf_alternating,pairedAlternating_apply]
  simp only [Pi.basisFun_apply,Matrix.toBilin'_single]
  let e : PairIndex r ≃ Fin (r*2) := finProdFinEquiv
  let term (π:Equiv.Perm (Fin (r*2))) : ℂ := ((sign π:ℤ):ℂ)*
    ∏ j : Fin r, (Matrix.reindex finProdFinEquiv finProdFinEquiv (pairMatrix b)) (π (e (j,0))) (π (e (j,1)))
  have hterm (π:Equiv.Perm (Fin (r*2))) : term π = 0 ∨ term π=∏ j,b j := by
    let τ : Equiv.Perm (PairIndex r) := e.symm.permCongr π
    have hs : sign τ=sign π := sign_permCongr e.symm π
    have he : term π=((sign τ:ℤ):ℂ)* ∏ j,pairMatrix b (τ (j,0)) (τ (j,1)) := by
      unfold term τ
      rw [hs]
      congr 1
    rw [he,pair_term]
    split <;> simp
  have hterm_one : term 1=∏ j,b j := by
    unfold term
    simp [e,Matrix.reindex_apply,Matrix.submatrix_apply,pairMatrix]
  change 0<(((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹*∑ π,term π).re
  have hn : 0<(∑ π : Equiv.Perm (Fin (r*2)),term π).re := by
    rw [Complex.re_sum]
    apply Finset.sum_pos'
    · intro π _
      rcases hterm π with h0|h1
      · simp [h0]
      · simpa [h1] using hb.le
    · exact ⟨1,Finset.mem_univ _,by simpa [hterm_one] using hb⟩
  have hscalar : ((2:ℂ)^r*(Nat.factorial r:ℂ))⁻¹=((((2:ℝ)^r*(Nat.factorial r:ℝ))⁻¹:ℝ):ℂ) := by push_cast; rfl
  rw [hscalar,Complex.re_ofReal_mul]
  positivity

#print axioms pair_term
#print axioms standard_pf_positive
#print axioms pair_perm_factor
#print axioms sign_pair_factor
#print axioms pair_matrix_permuted_entry
end
end XuGap.ActualU2PairPfStandard
