import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import LocalBounds.ShellRead
/-! Smooth complex test functions in the Euclidean coordinate
pair z. Real differentiation, complex-linear dependence on the
test, and support away from the central insertion are kept apart. -/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff ENat
namespace XuGap
open Compose UniformGradient
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

def Compose.euclideanSmooth : Subalgebra ℂ (Z → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := fun {f g} hf hg =>
    (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  mul_mem' := fun {f g} hf hg =>
    (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' := fun c => (show ContDiff ℝ ∞ (fun _ : Z => c) from contDiff_const)

abbrev Compose.euTest := ↥euclideanSmooth

theorem Compose.eu_smooth (f : euTest) : ContDiff ℝ ∞ f.val := f.property

theorem Compose.eu_differentiable (f : euTest) : Differentiable ℝ f.val :=
  (eu_smooth f).differentiable (by simp)

def Compose.euD (v : Z) : Module.End ℂ euTest where
  toFun f := ⟨fun x => fderiv ℝ f.val x v,
    ((eu_smooth f).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => f.val y + g.val y) x v = _
    rw [fderiv_add (eu_differentiable f x) (eu_differentiable g x)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => c • f.val y) x v = _
    rw [fderiv_const_smul (eu_differentiable f x)]
    rfl

theorem Compose.eu_derivative (v : Z) (f : euTest) (x : Z) :
    (euD v f).val x = fderiv ℝ f.val x v := rfl

theorem Compose.eu_leibniz (v : Z) (f g : euTest) :
    euD v (f*g) = euD v f * g + f * euD v g := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => f.val y * g.val y) x v =
    fderiv ℝ f.val x v * g.val x + f.val x * fderiv ℝ g.val x v
  rw [fderiv_mul (eu_differentiable f x) (eu_differentiable g x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem Compose.eu_commute (u v : Z) (f : euTest) :
    euD u (euD v f) = euD v (euD u f) := by
  apply Subtype.ext
  funext x
  have d := ((eu_smooth f).fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  have key (a b : Z) : (euD a (euD b f)).val x =
      fderiv ℝ (fderiv ℝ f.val) x a b := by
    change fderiv ℝ (fun y => fderiv ℝ f.val y b) x a = _
    rw [fderiv_clm_apply d (differentiableAt_const b)]
    simp
  rw [key,key]
  exact (eu_smooth f).contDiffAt.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) _ _

def Compose.euAnnulus : Submodule ℂ euTest where
  carrier := {f | ∀ x : Z, ‖x‖ < 1 ∨ 2 < ‖x‖ → f.val x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} h k x e => by
    change f.val x + g.val x = 0
    rw [h x e,k x e,add_zero]
  smul_mem' := fun c f h x e => by
    change c • f.val x = 0
    rw [h x e,smul_zero]

theorem Compose.eu_annulus_mul (g : euTest) {f : euTest} (h : f ∈ euAnnulus) :
    g*f ∈ euAnnulus := by
  intro x hx
  change g.val x * f.val x = 0
  rw [h x hx,mul_zero]

theorem Compose.eu_annulus_deriv (v : Z) {f : euTest} (h : f ∈ euAnnulus) :
    euD v f ∈ euAnnulus := by
  intro x hx
  have near : f.val =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
    rcases hx with a | a
    · filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds a)] with y hy
      exact h y (.inl hy)
    · filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds a)] with y hy
      exact h y (.inr hy)
  rw [eu_derivative,near.fderiv_eq,fderiv_const_apply]
  rfl

theorem Compose.eu_annulus_compact {f : euTest} (h : f ∈ euAnnulus) :
    HasCompactSupport f.val := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Z) 2) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun a => hx (h x (.inr a))

#print axioms XuGap.Compose.eu_smooth
#print axioms XuGap.Compose.eu_differentiable
#print axioms XuGap.Compose.eu_derivative
#print axioms XuGap.Compose.eu_leibniz
#print axioms XuGap.Compose.eu_commute
#print axioms XuGap.Compose.eu_annulus_mul
#print axioms XuGap.Compose.eu_annulus_deriv
#print axioms XuGap.Compose.eu_annulus_compact
end XuGap
