import YM.Work.F05.Calculus
import YM.PCalc.Chart
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! Exact second stationary equation on the author's actual tested
physical action at one Gold step and selected tag, not a fabricated
Hessian/force or a global smooth branch. -/
noncomputable section
set_option autoImplicit false
namespace YM.Work.F05
open YM Lattice RG Wilson Precision Tree Exterior Bloch Bid Filter Function
open scoped Topology ContDiff Matrix.Norms.Frobenius

variable {G : Gauge} {c f : Side} {S : StepData c f}
  (B : Forest S.ratio) (r : S.Choices) (p : Clip) (R : PathData G)

def actualAuthorTestedGradient432
    (xy : Dir G c × AxisChart G B) : AxisChart G B →L[ℝ] ℝ :=
  fderiv ℝ (tested B r p R xy.1) xy.2

theorem actualAuthorTestedStationarySecond432
    {ρ : Dir G c → AxisChart G B} (h : Critical B p R ρ) (x : Dir G c) :
    let J := actualAuthorTestedGradient432 B r p R
    let w := fun t : ℝ => (t • x,ρ (t • x))
    (fderiv ℝ (fderiv ℝ J) 0 (deriv w 0)) (deriv w 0) +
      (fderiv ℝ J 0) (deriv (deriv w) 0) = 0 := by
  dsimp only
  let J := actualAuthorTestedGradient432 B r p R
  let ray := fun t : ℝ => t • x
  let w := fun t : ℝ => (ray t,ρ (ray t))
  have hr : ContDiffAt ℝ ω ray 0 := contDiffAt_id.smul contDiffAt_const
  have hr0 : ray 0 = 0 := zero_smul ℝ x
  have hw0 : w 0 = 0 := by simp [w,hr0,h.1]
  have hρ : ContDiffAt ℝ ω ρ (ray 0) := by rw [hr0]; exact h.2.1
  have hw : ContDiffAt ℝ ω w 0 := hr.prodMk (hρ.comp 0 hr)
  have hJ : ContDiffAt ℝ ω J 0 := curve_partial (h.2.2 r).1
  have ht : Tendsto ray (𝓝 0) (𝓝 0) := by
    simpa only [hr0] using hr.continuousAt.tendsto
  have hzero : (J ∘ w) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    filter_upwards [ht.eventually (h.2.2 r).2] with t hs
    exact hs.fderiv
  have hwt : Tendsto w (𝓝 0) (𝓝 0) := by
    simpa only [hw0] using hw.continuousAt.tendsto
  have hder : deriv (J ∘ w) =ᶠ[𝓝 (0:ℝ)]
      fun t => (fderiv ℝ J (w t)) (deriv w t) := by
    filter_upwards [hw.eventually (by simp),
      hwt.eventually (hJ.eventually (by simp))] with t ha hb
    exact ((hb.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
      (ha.differentiableAt (by simp)).hasDerivAt).deriv
  have hderzero : deriv (J ∘ w) =ᶠ[𝓝 (0:ℝ)] (fun _ => 0) := by
    simpa using hzero.deriv
  have hJ' : ContDiffAt ℝ ω (fderiv ℝ J) (w 0) := by
    rw [hw0]
    exact hJ.fderiv_right (m:=ω) (by simp)
  have hd1 := (hJ'.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
    (hw.differentiableAt (by simp)).hasDerivAt
  have hd2 := ((hw.derivWithin (m:=1) (by simp)).differentiableAt
    (by simp)).hasDerivAt
  have hd := hd1.clm_apply hd2
  have hconst : (fun _ : ℝ => (0:AxisChart G B →L[ℝ] ℝ)) =ᶠ[𝓝 (0:ℝ)]
      fun t => (fderiv ℝ J (w t)) (deriv w t) :=
    hderzero.symm.trans hder
  have hf := hd.congr_of_eventuallyEq hconst
  have hz := hf.unique (hasDerivAt_const 0 (0:AxisChart G B →L[ℝ] ℝ))
  simpa only [hw0] using hz

end YM.Work.F05
#print axioms YM.Work.F05.actualAuthorTestedStationarySecond432
