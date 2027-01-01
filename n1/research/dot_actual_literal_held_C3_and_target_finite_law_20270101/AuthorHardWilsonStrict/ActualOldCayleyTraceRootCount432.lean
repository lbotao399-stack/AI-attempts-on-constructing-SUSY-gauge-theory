import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic
noncomputable section
open Polynomial
namespace ActualOldCayleyTraceRootCount
/-- A nonzero target trace cuts the Cayley circle in at most two points.
    The equation is obtained by clearing the strictly positive denominator
    1+t² of diag((1−t²+2it)/(1+t²),conj). -/
theorem count (a b τ:ℝ) (hτ:τ≠0) (n:ℕ) :
    (Finset.univ.filter (fun k:Fin n=>
      (-2*a-τ)*(k.val:ℝ)^2-4*b*(k.val:ℝ)+(2*a-τ)=0)).card ≤ 2 := by
  classical
  let p:ℝ[X] := C (-2*a-τ)*X^2 + C (-4*b)*X + C (2*a-τ)
  have hp:p≠0 := by
    intro h
    have h0 : p.coeff 0=0 := by rw [h]; simp
    have h2 : p.coeff 2=0 := by rw [h]; simp
    have e0 : 2*a-τ=0 := by simpa [p,coeff_add,coeff_C_mul,coeff_X_pow] using h0
    have e2 : -2*a-τ=0 := by
      simp only [p,coeff_add,coeff_C_mul,coeff_X_pow,coeff_X] at h2
      norm_num at h2
      linarith only [h2]
    exact hτ (by linarith)
  have hd : p.natDegree≤2 := by
    unfold p
    apply (natDegree_add_le _ _).trans
    apply max_le
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_mul_le.trans (by simp only [natDegree_C,natDegree_X_pow,natDegree_X,zero_add]; omega))
      · exact (natDegree_mul_le.trans (by simp only [natDegree_C,natDegree_X_pow,natDegree_X,zero_add]; omega))
    · simp only [natDegree_C];omega
  let S := Finset.univ.filter (fun k:Fin n=>
      (-2*a-τ)*(k.val:ℝ)^2-4*b*(k.val:ℝ)+(2*a-τ)=0)
  have hm : S.image (fun k:Fin n=>(k.val:ℝ)) ⊆ p.roots.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    apply Multiset.mem_toFinset.mpr
    apply (Polynomial.mem_roots hp).mpr
    have e := (Finset.mem_filter.mp hi).2
    unfold Polynomial.IsRoot
    simpa [p,sub_eq_add_neg,neg_mul] using e
  have hcard : (S.image fun k:Fin n=>(k.val:ℝ)).card=S.card :=
    Finset.card_image_of_injective S (fun i j h=> Fin.ext (Nat.cast_injective h))
  change S.card≤2
  rw [←hcard]
  exact (Finset.card_le_card hm).trans ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans hd))
end ActualOldCayleyTraceRootCount
#print axioms ActualOldCayleyTraceRootCount.count
