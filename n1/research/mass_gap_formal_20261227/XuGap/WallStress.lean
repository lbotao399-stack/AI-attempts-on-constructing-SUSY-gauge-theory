import XuGap.HookLocality
import XuGap.HookStrip

/-!
# Conservation and the residual vector test

Both indices of T are raised. Locality permits the spatial cutoff
to be moved inside a derivative of any strip-supported test. Applying
conservation to χ times the residual then gives zero.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

variable {M : Type*} [AddCommGroup M] [Module ℝ M] {K : Set Momentum}

structure RaisedStress (M : Type*) [AddCommGroup M] [Module ℝ M] (K : Set Momentum) where
  T : HookIdx → HookIdx → HookFn →ₗ[ℝ] M
  conserve : ∀ j (f : HookFn), HasCompactSupport f.val → ∑ k, T j k (hookD k f) = 0
  locality : ∀ j k, BoundaryLocal K (T j k)

variable (B : RaisedStress M K) {R : ℝ}

theorem RaisedStress.residual_zero (hr : 0 < R) (hs : apart (hookShell R) K)
    (a : HookIdx → ℝ) (j : HookIdx) :
    ∑ k, B.T j k (hookChi R * hookD k (hookResidual R a j)) = 0 := by
  have hf := hook_strip_residual hr a j
  have hc := B.conserve j _ (hookChi_compact hr hf)
  have e (k : HookIdx) := (B.locality j k).parts hr hs hf k
  simpa only [e] using hc

theorem hookD_theta_away (R : ℝ) {i : HookIdx} (hi : i ≠ 0) :
    hookD i (hookTheta R) = 0 := by
  ext x
  rw [hookD_theta,if_neg hi]
  rfl

theorem RaisedStress.ordinary (hr : 0 < R) (hs : apart (hookShell R) K)
    (a : HookIdx → ℝ) (j : HookIdx) :
    (∑ k, B.T j k (hookChi R * hookD k (hookGrad.w (hookPotential R a) j))) =
      a j • B.T j 0 (hookChi R * hookD 0 (hookTheta R)) := by
  have h := B.residual_zero hr hs a j
  simp only [hookResidual,map_sub,map_smul,mul_sub,Finset.sum_sub_distrib] at h
  rw [sub_eq_zero.mp h,Finset.sum_eq_single (0 : HookIdx)]
  · let L : HookFn →ₗ[ℝ] HookFn := Algebra.lmul ℝ HookFn (hookChi R)
    change B.T j 0 (L (a j • hookD 0 (hookTheta R))) = _
    rw [map_smul,map_smul]
    rfl
  · intro k _ hk
    rw [hookD_theta_away R hk,show a j • (0 : HookFn) = 0 by ext x; exact mul_zero _,
      mul_zero,map_zero]
  · simp

#print axioms XuGap.RaisedStress.residual_zero
#print axioms XuGap.hookD_theta_away
#print axioms XuGap.RaisedStress.ordinary

end XuGap
