import ActualAuthorTestedStationarySecond432
import YM.Work.F05.Graphs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Abel

/-! Literal actual stationary Hessian and second force of the original
tested action, with uniqueness from the author's own PriceGap.
Source-only native candidate. -/
noncomputable section
set_option autoImplicit false
namespace YM.Work.F05
open YM Lattice RG Wilson Precision Tree Exterior Bloch Bid Filter Function
open scoped Topology ContDiff Matrix.Norms.Frobenius

variable {G : Gauge} {c f : Side} {S : StepData c f}
  (B : Forest S.ratio) (r : S.Choices) (p : Clip) (R : PathData G)

def actualAuthorActiveHessian432 :
    AxisChart G B →L[ℝ] (AxisChart G B →L[ℝ] ℝ) :=
  (fderiv ℝ (actualAuthorTestedGradient432 B r p R) 0).comp
    (ContinuousLinearMap.inr ℝ (Dir G c) (AxisChart G B))

theorem actualAuthorActiveHessianApply432
    {ρ : Dir G c → AxisChart G B} (h : Critical B p R ρ)
    (v w : AxisChart G B) :
    actualAuthorActiveHessian432 B r p R v w =
      bend (tested B r p R 0) 0 v w := by
  let J := actualAuthorTestedGradient432 B r p R
  let E := ContinuousLinearMap.inr ℝ (Dir G c) (AxisChart G B)
  have hJ : ContDiffAt ℝ ω J 0 := curve_partial (h.2.2 r).1
  have he : J ∘ E = fderiv ℝ (tested B r p R 0) := rfl
  have hder : fderiv ℝ (J ∘ E) 0 =
      (fderiv ℝ J (E 0)).comp E :=
    (((show DifferentiableAt ℝ J (E 0) from
      by rw [map_zero]; exact hJ.differentiableAt (by simp)).hasFDerivAt).comp 0
        E.hasFDerivAt).fderiv
  rw [map_zero,he] at hder
  change ((fderiv ℝ J 0).comp E) v w =
    (fderiv ℝ (fderiv ℝ (tested B r p R 0)) 0) v w
  rw [hder]

theorem actualAuthorActiveHessianInjective432
    {ρ : Dir G c → AxisChart G B} (h : Critical B p R ρ)
    {η : ℝ} (hη : 0 < η) (gap : PriceGap B p R η) :
    Function.Injective (actualAuthorActiveHessian432 B r p R) := by
  intro v w hEq
  by_contra hn
  let d := v-w
  have hd : d ≠ 0 := sub_ne_zero.mpr hn
  have hz : actualAuthorActiveHessian432 B r p R d = 0 := by
    simp [d,map_sub,hEq]
  have hp := tested_diag hη gap r d hd
  rw [← actualAuthorActiveHessianApply432 B r p R h d d,hz] at hp
  exact (lt_irrefl (0:ℝ)) hp

/-- The actual force equation, with z2 the full second derivative of
the same physical stationary chart. No unproved generic invertibility:
the author's PriceGap proves uniqueness of any solution. -/
theorem actualAuthorTestedForceEquation432
    {ρ : Dir G c → AxisChart G B} (h : Critical B p R ρ)
    (x : Dir G c) :
    let J := actualAuthorTestedGradient432 B r p R
    let z := fun t : ℝ => ρ (t • x)
    let v := (x,deriv z 0)
    actualAuthorActiveHessian432 B r p R (deriv (deriv z) 0) =
      - (fderiv ℝ (fderiv ℝ J) 0 v) v := by
  dsimp only
  let J := actualAuthorTestedGradient432 B r p R
  let z := fun t : ℝ => ρ (t • x)
  let w := fun t : ℝ => (t • x,z t)
  have hz : ContDiffAt ℝ ω z 0 := by
    have hr : ContDiffAt ℝ ω (fun t : ℝ => t • x) 0 :=
      contDiffAt_id.smul contDiffAt_const
    have hρ : ContDiffAt ℝ ω ρ ((0:ℝ) • x) := by
      simpa only [zero_smul] using h.2.1
    exact hρ.comp 0 hr
  have hw : deriv w =ᶠ[𝓝 (0:ℝ)] fun t => (x,deriv z t) := by
    filter_upwards [hz.eventually (by simp)] with t ht
    have hr : HasDerivAt (fun s : ℝ => s • x) x t := by
      simpa using (hasDerivAt_id t).smul_const x
    exact (hr.prodMk (ht.differentiableAt (by simp)).hasDerivAt).deriv
  have hw1 : deriv w 0 = (x,deriv z 0) := hw.self_of_nhds
  have hzd := ((hz.derivWithin (m:=1) (by simp)).differentiableAt
    (by simp)).hasDerivAt
  have hw2 : deriv (deriv w) 0 = (0,deriv (deriv z) 0) := by
    rw [hw.deriv_eq]
    exact ((hasDerivAt_const 0 x).prodMk hzd).deriv
  have hf := actualAuthorTestedStationarySecond432 B r p R h x
  change (fderiv ℝ (fderiv ℝ J) 0 (deriv w 0)) (deriv w 0) +
    (fderiv ℝ J 0) (deriv (deriv w) 0) = 0 at hf
  rw [hw1,hw2] at hf
  change (fderiv ℝ J 0) (0,deriv (deriv z) 0) =
    - (fderiv ℝ (fderiv ℝ J) 0 (x,deriv z 0)) (x,deriv z 0)
  calc
    _ = ((fderiv ℝ (fderiv ℝ J) 0 (x,deriv z 0)) (x,deriv z 0) +
      (fderiv ℝ J 0) (0,deriv (deriv z) 0)) -
      (fderiv ℝ (fderiv ℝ J) 0 (x,deriv z 0)) (x,deriv z 0) := by abel
    _ = _ := by rw [hf,zero_sub]

end YM.Work.F05
#print axioms YM.Work.F05.actualAuthorActiveHessianInjective432
#print axioms YM.Work.F05.actualAuthorTestedForceEquation432
