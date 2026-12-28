import XuGap.HookDivergence
import XuGap.HookLocality
import XuGap.HookStrip

/-!
# The axial boundary term of Xu E.1

Use the three-form with all indices raised, J̃ⁱʲᵐ = εⁱʲᵐⁿ Jₙ.
Its divergence is Fⁱʲ, with a minus sign in the test convention.
The two required transpositions are the only properties of ε used.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {K : Set Momentum}

structure DualCurrent (M : Type*) [AddCommGroup M] [Module ℝ M] (K : Set Momentum) where
  form : HookIdx → HookIdx → HookIdx → HookFn →ₗ[ℝ] M
  exchange : ∀ i j m, form i j m = -form m j i
  last : ∀ i j m, form i j m = -form i m j
  locality : ∀ i j m, BoundaryLocal K (form i j m)

theorem hookD_support (i : HookIdx) (f : HookFn) :
    tsupport (hookD i f).val ⊆ tsupport f.val := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  apply tsupport_fderiv_subset ℝ
  refine subset_tsupport _ ?_
  intro h
  apply hx
  change fderiv ℝ f.val x (hookUnit i) = 0
  rw [h]
  rfl

variable (J : DualCurrent M K)

def DualCurrent.F (i j : HookIdx) : HookFn →ₗ[ℝ] M :=
  -∑ m, (J.form i j m).comp (hookD m)

theorem DualCurrent.eval (i j : HookIdx) (f : HookFn) :
    J.F i j f = -∑ m, J.form i j m (hookD m f) := by
  rw [DualCurrent.F,LinearMap.neg_apply,LinearMap.sum_apply]
  rfl

theorem DualCurrent.remote (i j : HookIdx) : BoundaryLocal K (J.F i j) := by
  intro f hc hs
  rw [J.eval]
  refine neg_eq_zero.mpr (Finset.sum_eq_zero ?_)
  intro m _
  have he := hookD_support m f
  exact J.locality i j m _ (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) he)
    (fun x hx => hs x (he hx))

theorem DualCurrent.first_sum (w : HookIdx → HookFn) (R : ℝ) (j : HookIdx) :
    (∑ i, ∑ m, J.form i j m (hookChi R * hookD m (hookD i (w j)))) = 0 := by
  apply skew_contract
  intro i m
  rw [J.exchange i j m,LinearMap.neg_apply,hookD_swap m i]

theorem DualCurrent.second_sum (w : HookIdx → HookFn) (R : ℝ) (i : HookIdx) :
    (∑ j, ∑ m, J.form i j m (hookChi R * hookD m (hookD j (w i)))) = 0 := by
  apply skew_contract
  intro j m
  rw [J.last i j m,LinearMap.neg_apply,hookD_swap m j]

theorem DualCurrent.bulk_zero (w : HookIdx → HookFn) (R : ℝ) :
    (∑ i, ∑ j, ∑ m, J.form i j m
      (hookChi R * hookD m (hookGrad.curl w i j))) = 0 := by
  simp only [TestDerivatives.curl,hookGrad,map_sub,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun i j => ∑ m, J.form i j m
    (hookChi R * hookD m (hookD i (w j))))]
  simp only [J.first_sum,J.second_sum,Finset.sum_const_zero,sub_zero]

theorem DualCurrent.boundary_zero {R : ℝ} (hr : 0 < R) (hs : apart (hookShell R) K)
    (a : HookIdx → ℝ) :
    (∑ i, ∑ j, J.F i j (hookChi R * hookGrad.curl
      (hookGrad.w (hookPotential R a)) i j)) = 0 := by
  have e (i j m : HookIdx) :=
    (J.locality i j m).parts hr hs (hook_strip_dw hr a i j) m
  simp only [J.eval,e,Finset.sum_neg_distrib,J.bulk_zero,neg_zero]

#print axioms XuGap.hookD_support
#print axioms XuGap.DualCurrent.eval
#print axioms XuGap.DualCurrent.remote
#print axioms XuGap.DualCurrent.first_sum
#print axioms XuGap.DualCurrent.second_sum
#print axioms XuGap.DualCurrent.bulk_zero
#print axioms XuGap.DualCurrent.boundary_zero

end XuGap
