import XuGap.ContinuumGap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Take the unit annulus in the same four real coordinates as the separated observables. The derivatives of one radial cutoff belong to its test space. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open scoped Classical ComplexConjugate ContDiff ENat

def smoothFour : Subalgebra ℂ (Momentum → ℂ) where
  carrier := {f | ContDiff ℝ ∞ f}
  add_mem' := fun {f g} hf hg =>
    (show ContDiff ℝ ∞ f from hf).add (show ContDiff ℝ ∞ g from hg)
  mul_mem' := fun {f g} hf hg =>
    (show ContDiff ℝ ∞ f from hf).mul (show ContDiff ℝ ∞ g from hg)
  algebraMap_mem' := fun c => (show ContDiff ℝ ∞ (fun _ : Momentum => c) from contDiff_const)

abbrev SmoothFour := ↥smoothFour

theorem shape_smooth (f : SmoothFour) : ContDiff ℝ ∞ f.val := f.property

theorem shape_differentiable (f : SmoothFour) : Differentiable ℝ f.val :=
  (shape_smooth f).differentiable (by simp)

def shapePartial (v : Momentum) : Module.End ℂ SmoothFour where
  toFun f := ⟨fun x => fderiv ℝ f.val x v,
    ((shape_smooth f).fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const⟩
  map_add' f g := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => f.val y + g.val y) x v = _
    rw [fderiv_add (shape_differentiable f x) (shape_differentiable g x)]
    rfl
  map_smul' c f := by
    apply Subtype.ext
    funext x
    change fderiv ℝ (fun y => c • f.val y) x v = _
    rw [fderiv_const_smul (shape_differentiable f x)]
    rfl

theorem shape_derivative (v : Momentum) (f : SmoothFour) (x : Momentum) :
    (shapePartial v f).val x = fderiv ℝ f.val x v := rfl

theorem shape_leibniz (v : Momentum) (f g : SmoothFour) :
    shapePartial v (f*g) = shapePartial v f * g + f * shapePartial v g := by
  apply Subtype.ext
  funext x
  change fderiv ℝ (fun y => f.val y * g.val y) x v =
    fderiv ℝ f.val x v * g.val x + f.val x * fderiv ℝ g.val x v
  rw [fderiv_mul (shape_differentiable f x) (shape_differentiable g x)]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  ring

theorem shape_commute (u v : Momentum) (f : SmoothFour) :
    shapePartial u (shapePartial v f) = shapePartial v (shapePartial u f) := by
  apply Subtype.ext
  funext x
  have d := ((shape_smooth f).fderiv_right (m:=∞) (by simp)).differentiable (by simp) x
  have key (a b : Momentum) : (shapePartial a (shapePartial b f)).val x =
      fderiv ℝ (fderiv ℝ f.val) x a b := by
    change fderiv ℝ (fun y => fderiv ℝ f.val y b) x a = _
    rw [fderiv_clm_apply d (differentiableAt_const b)]
    simp
  rw [key,key]
  exact (shape_smooth f).contDiffAt.isSymmSndFDerivAt
    (by simp; exact WithTop.coe_le_coe.mpr (le_top : (2:ℕ∞) ≤ ⊤)) _ _

def fixedAnnulus : Submodule ℂ SmoothFour where
  carrier := {f | ∀ x : Momentum, ‖x‖ < 1 ∨ 2 < ‖x‖ → f.val x = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {f g} h k x e => by
    change f.val x + g.val x = 0
    rw [h x e,k x e,add_zero]
  smul_mem' := fun c f h x e => by
    change c • f.val x = 0
    rw [h x e,smul_zero]

theorem shape_annulus_mul (g : SmoothFour) {f : SmoothFour} (h : f ∈ fixedAnnulus) :
    g*f ∈ fixedAnnulus := by
  intro x hx
  change g.val x * f.val x = 0
  rw [h x hx,mul_zero]

theorem shape_annulus_deriv (v : Momentum) {f : SmoothFour} (h : f ∈ fixedAnnulus) :
    shapePartial v f ∈ fixedAnnulus := by
  intro x hx
  have near : f.val =ᶠ[𝓝 x] fun _ => (0:ℂ) := by
    rcases hx with a | a
    · filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds a)] with y hy
      exact h y (.inl hy)
    · filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds a)] with y hy
      exact h y (.inr hy)
  rw [shape_derivative,near.fderiv_eq,fderiv_const_apply]
  rfl

theorem shape_annulus_compact {f : SmoothFour} (h : f ∈ fixedAnnulus) :
    HasCompactSupport f.val := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Momentum) 2) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun a => hx (h x (.inr a))

def annularBump : ContDiffBump (0 : Momentum) := ⟨1,2,by norm_num,by norm_num⟩

def annularCut : SmoothFour :=
  ⟨fun z => (annularBump z : ℂ),show ContDiff ℝ ∞ _ from
    Complex.ofRealCLM.contDiff.comp (annularBump.contDiff (n:=⊤))⟩

theorem shape_cutoff_one {z : Momentum} (h : ‖z‖ ≤ 1) : annularCut.val z = 1 := by
  change (annularBump z : ℂ) = 1
  rw [annularBump.one_of_mem_closedBall (by rw [Metric.mem_closedBall,dist_zero_right]; exact h),
    Complex.ofReal_one]

theorem shape_cutoff_zero {z : Momentum} (h : 2 ≤ ‖z‖) : annularCut.val z = 0 := by
  change (annularBump z : ℂ) = 0
  rw [annularBump.zero_of_le_dist (by rw [dist_zero_right]; exact h),Complex.ofReal_zero]

theorem shape_cutoff_deriv (v : Momentum) : shapePartial v annularCut ∈ fixedAnnulus := by
  intro x hx
  have near : ∃ c : ℂ, annularCut.val =ᶠ[𝓝 x] fun _ => c := by
    rcases hx with h|h
    · refine ⟨1,?_⟩
      filter_upwards [continuousAt_id.norm.eventually (gt_mem_nhds h)] with y hy
      exact shape_cutoff_one (le_of_lt hy)
    · refine ⟨0,?_⟩
      filter_upwards [continuousAt_id.norm.eventually (lt_mem_nhds h)] with y hy
      exact shape_cutoff_zero (le_of_lt hy)
  obtain ⟨c,hc⟩ := near
  rw [shape_derivative,hc.fderiv_eq,fderiv_const_apply]
  rfl

#print axioms XuGap.NativeSchwartz.smoothFour
#print axioms XuGap.NativeSchwartz.SmoothFour
#print axioms XuGap.NativeSchwartz.shape_smooth
#print axioms XuGap.NativeSchwartz.shape_differentiable
#print axioms XuGap.NativeSchwartz.shapePartial
#print axioms XuGap.NativeSchwartz.shape_derivative
#print axioms XuGap.NativeSchwartz.shape_leibniz
#print axioms XuGap.NativeSchwartz.shape_commute
#print axioms XuGap.NativeSchwartz.fixedAnnulus
#print axioms XuGap.NativeSchwartz.shape_annulus_mul
#print axioms XuGap.NativeSchwartz.shape_annulus_deriv
#print axioms XuGap.NativeSchwartz.shape_annulus_compact
#print axioms XuGap.NativeSchwartz.annularBump
#print axioms XuGap.NativeSchwartz.annularCut
#print axioms XuGap.NativeSchwartz.shape_cutoff_one
#print axioms XuGap.NativeSchwartz.shape_cutoff_zero
#print axioms XuGap.NativeSchwartz.shape_cutoff_deriv
end XuGap.NativeSchwartz
