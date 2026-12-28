import XuGap.TransferKernel
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Smooth spacetime coefficients for the hook test (Xu E.1)

Only the products with the cutoff will be smeared. The polynomial
potential, the step and the spatial cutoff individually need not be
Schwartz functions.
-/
noncomputable section
open Filter Topology Set
open scoped ContDiff ENat
namespace XuGap

abbrev HookIdx := Fin 4

def smoothCoefficients : Subalgebra ℝ (Momentum → ℝ) where
  carrier := {f | ContDiff ℝ ∞ f}
  mul_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  add_mem' := fun {f g} hf hg => (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' := fun r => (show ContDiff ℝ ∞ (fun _ : Momentum => r) from contDiff_const)
  zero_mem' := (show ContDiff ℝ ∞ (fun _ : Momentum => (0 : ℝ)) from contDiff_const)
  one_mem' := (show ContDiff ℝ ∞ (fun _ : Momentum => (1 : ℝ)) from contDiff_const)

abbrev HookFn := ↥smoothCoefficients

theorem hook_smooth (f : HookFn) : ContDiff ℝ ∞ f.val := f.property

theorem hook_diff (f : HookFn) : Differentiable ℝ f.val :=
  (hook_smooth f).differentiable (by simp)

def hookUnit (i : HookIdx) : Momentum := EuclideanSpace.single i 1

def hookD (i : HookIdx) : HookFn →ₗ[ℝ] HookFn where
  toFun f := ⟨fun x => fderiv ℝ f.val x (hookUnit i),
    ((hook_smooth f).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    ext x
    change fderiv ℝ (fun y => f.val y + g.val y) x (hookUnit i) =
      fderiv ℝ f.val x (hookUnit i) + fderiv ℝ g.val x (hookUnit i)
    rw [fderiv_add (hook_diff f x) (hook_diff g x)]
    rfl
  map_smul' c f := by
    ext x
    change fderiv ℝ (fun y => c • f.val y) x (hookUnit i) = c • fderiv ℝ f.val x (hookUnit i)
    rw [fderiv_const_smul (hook_diff f x)]
    rfl

theorem hookD_mul (i : HookIdx) (f g : HookFn) :
    hookD i (f * g) = hookD i f * g + f * hookD i g := by
  ext x
  change fderiv ℝ (fun y => f.val y * g.val y) x (hookUnit i) =
    fderiv ℝ f.val x (hookUnit i) * g.val x + f.val x * fderiv ℝ g.val x (hookUnit i)
  rw [fderiv_mul (hook_diff f x) (hook_diff g x)]
  simp [mul_comm,add_comm]

theorem hookD_one (i : HookIdx) : hookD i 1 = 0 := by
  ext x
  change fderiv ℝ (1 : Momentum → ℝ) x (hookUnit i) = 0
  rw [fderiv_one]
  rfl

theorem hookD_local (i : HookIdx) {f g : HookFn} {x : Momentum}
    (h : f.val =ᶠ[𝓝 x] g.val) : (hookD i f).val =ᶠ[𝓝 x] (hookD i g).val := by
  filter_upwards [h.fderiv (𝕜 := ℝ)] with y hy
  exact DFunLike.congr_fun hy (hookUnit i)

theorem hookD_pair (f : HookFn) (i j : HookIdx) (x : Momentum) :
    (hookD i (hookD j f)).val x =
    fderiv ℝ (fderiv ℝ f.val) x (hookUnit i) (hookUnit j) := by
  have h := ((hook_smooth f).fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  have e := h.hasFDerivAt.clm_apply (hasFDerivAt_const (hookUnit j) x (𝕜 := ℝ))
  change fderiv ℝ (fun y => fderiv ℝ f.val y (hookUnit j)) x (hookUnit i) = _
  rw [e.fderiv]
  simp

theorem hookD_swap (i j : HookIdx) (f : HookFn) :
    hookD i (hookD j f) = hookD j (hookD i f) := by
  ext x
  rw [hookD_pair,hookD_pair]
  exact ((hook_smooth f).contDiffAt.isSymmSndFDerivAt (by
    simp
    exact WithTop.coe_le_coe.mpr (le_top (a := (2 : ℕ∞))))).eq _ _

#print axioms XuGap.hook_smooth
#print axioms XuGap.hook_diff
#print axioms XuGap.hookD_mul
#print axioms XuGap.hookD_one
#print axioms XuGap.hookD_local
#print axioms XuGap.hookD_pair
#print axioms XuGap.hookD_swap

end XuGap
