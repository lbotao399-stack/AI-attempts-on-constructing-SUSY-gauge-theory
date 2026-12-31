import Mathlib.Analysis.Complex.Polynomial.Basic

/-! A zero-free disk controls relative growth of a complex polynomial by its number of roots with multiplicity. -/
noncomputable section
namespace SeaDisk
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped BigOperators
open Polynomial
variable {P Q : ℂ[X]} {z y : ℂ} {d k j : ℕ} {r b : ℝ}
variable {xs : Multiset ℂ} {s : ℝ}

def rootProduct (xs : Multiset ℂ) (z : ℂ) := (xs.map (fun w => z-w)).prod

theorem factor_value (P : ℂ[X]) (z : ℂ) :
    P.eval z = P.leadingCoeff * rootProduct P.roots z := by
  have h := eq_prod_roots_of_splits (IsAlgClosed.splits P)
  rw [Polynomial.map_id,RingHom.id_apply] at h
  conv_lhs => rw [h,eval_mul,eval_C,eval_multiset_prod,Multiset.map_map]
  simp only [comp_def,eval_sub,eval_X,eval_C,rootProduct]

theorem root_bound (h : ∀ w ∈ xs, r ≤ ‖w‖) (p : 0 < r) (z : ℂ) :
    ‖rootProduct xs z‖ ≤ (1+‖z‖/r)^xs.card * ‖rootProduct xs 0‖ := by
  induction xs using Multiset.induction_on with
  | empty => simp [rootProduct]
  | cons w l ih =>
    have b := h w (Multiset.mem_cons_self _ _)
    have y := ih (fun i t => h _ (Multiset.mem_cons_of_mem t))
    have e : ‖z-w‖ ≤ (1+‖z‖/r) * ‖(0:ℂ)-w‖ := by
      rw [zero_sub,norm_neg,add_mul,one_mul]
      apply (norm_sub_le z w).trans
      rw [add_comm]
      exact add_le_add le_rfl ((div_mul_cancel₀ ‖z‖ p.ne').ge.trans
        (mul_le_mul_of_nonneg_left b (by positivity)))
    simp only [Multiset.card_cons,pow_succ',rootProduct,Multiset.map_cons,
      Multiset.prod_cons,norm_mul] at y ⊢
    rw [mul_mul_mul_comm]
    exact mul_le_mul e y (norm_nonneg _) (by positivity)

#print axioms SeaDisk.rootProduct
#print axioms SeaDisk.factor_value
#print axioms SeaDisk.root_bound

end SeaDisk
end
