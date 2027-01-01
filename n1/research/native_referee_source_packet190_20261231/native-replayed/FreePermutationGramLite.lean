import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! Exact factorial normalization of opening the free Wick particle legs.
The double symmetrizer/antisymmetrizer inner product divided by r! equals
the single permanent/determinant pairing. No unexplained combinatorial
normalization. -/
namespace FreePermutationGramLite
open Equiv
open scoped BigOperators
noncomputable section

def permWeight {r:ℕ} (fermionic:Bool) (σ:Equiv.Perm (Fin r)):ℂ :=
  if fermionic then (((Equiv.Perm.sign σ:ℤˣ):ℤ):ℂ) else 1

theorem permWeight_mul {r:ℕ} (b:Bool) (σ τ:Equiv.Perm (Fin r)) :
    permWeight b (σ*τ)=permWeight b σ*permWeight b τ := by
  cases b <;> simp [permWeight,Equiv.Perm.sign_mul,Int.cast_mul]

theorem permWeight_inv {r:ℕ} (b:Bool) (σ:Equiv.Perm (Fin r)) :
    permWeight b σ⁻¹=permWeight b σ := by
  cases b <;> simp [permWeight,Equiv.Perm.sign_inv]

def relative {r:ℕ} (b:Bool) (K:Fin r→Fin r→ℂ) (σ:Equiv.Perm (Fin r)):ℂ :=
  permWeight b σ*∏ i,K i (σ i)

theorem relative_term {r:ℕ} (b:Bool) (K:Fin r→Fin r→ℂ)
    (π τ:Equiv.Perm (Fin r)) :
    permWeight b π*permWeight b τ*(∏ i,K (π i) (τ i)) =
      relative b K (τ*π⁻¹) := by
  have h : (∏ i,K (π i) (τ i))=∏ j,K j ((τ*π⁻¹) j) := by
    apply Fintype.prod_equiv π _ _
    intro i
    simp [Equiv.Perm.mul_apply]
  rw [relative,permWeight_mul,permWeight_inv,h]
  ring

theorem sum_relative {r:ℕ} (b:Bool) (K:Fin r→Fin r→ℂ)
    (π:Equiv.Perm (Fin r)) :
    ∑ τ:Equiv.Perm (Fin r),relative b K (τ*π⁻¹)=
      ∑ σ:Equiv.Perm (Fin r),relative b K σ := by
  exact Fintype.sum_equiv (Equiv.mulRight π⁻¹) _ _ (fun _=>rfl)

theorem double_pairing {r:ℕ} (b:Bool) (K:Fin r→Fin r→ℂ) :
    (∑ π:Equiv.Perm (Fin r),∑ τ:Equiv.Perm (Fin r),
      permWeight b π*permWeight b τ*(∏ i,K (π i) (τ i))) =
      (r.factorial:ℂ)*(∑ σ:Equiv.Perm (Fin r),relative b K σ) := by
  simp only [relative_term,sum_relative,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]

theorem factorial_pairing {r:ℕ} (b:Bool) (K:Fin r→Fin r→ℂ) :
    (r.factorial:ℂ)⁻¹ *
      (∑ π:Equiv.Perm (Fin r),∑ τ:Equiv.Perm (Fin r),
      permWeight b π*permWeight b τ*(∏ i,K (π i) (τ i))) =
      ∑ σ:Equiv.Perm (Fin r),relative b K σ := by
  rw [double_pairing,←mul_assoc,inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero r),one_mul]

#print axioms FreePermutationGramLite.relative_term
#print axioms FreePermutationGramLite.double_pairing
#print axioms FreePermutationGramLite.factorial_pairing
end
end FreePermutationGramLite
