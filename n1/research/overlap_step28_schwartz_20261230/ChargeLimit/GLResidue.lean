import ChargeLimit.GLDirection

/-! Smooth dependence of the actual second Taylor coefficient on radius, relative mass and incoming direction. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
  {R H : E → ℝ} {U V W : E → Space}

def coefficient (i j : Fin 4) (r h : ℝ) (u : Space) :=
  Screening.quad (total i j r h u)

lemma coefficient_dir (i j : Fin 4) (hs : Safe r h u) :
    coefficient i j r h u = (1/2:ℝ) * dir (dir (model i j)) ((r,h,u),0) := by
  have he := twice (F:=model i j) (p:=((r,h,u),0)) (t:=0) (model_smooth i j hs)
  exact congrArg ((1/2:ℝ) * ·) he

lemma base_smooth (i j : Fin 4) (hs : Safe r h u) :
    ContDiffAt ℝ ∞ (fun p : Base => coefficient i j p.1 p.2.1 p.2.2) (r,h,u) := by
  have ha := dir_smooth (dir_smooth (model_smooth i j hs))
  have hc : ContDiffAt ℝ ∞ (fun p : Base => (p,(0:ℝ))) (r,h,u) := by fun_prop
  apply (contDiffAt_const (c:=(1/2:ℝ)) |>.mul (ha.comp (f:=fun p : Base => (p,(0:ℝ))) (r,h,u) hc)).congr_of_eventuallyEq
  have ho : ∀ᶠ p : Base in 𝓝 (r,h,u), Safe p.1 p.2.1 p.2.2 := by
    rcases hs with hh|hu
    · have hh' : ContinuousAt (fun p : Base => p.2.1) (r,h,u) := by fun_prop
      filter_upwards [hh'.eventually_ne hh] with p hp using Or.inl hp
    have hv : ContinuousAt (fun p : Base => p.2.2) (r,h,u) := by fun_prop
    have h₁ : ∀ᶠ p : Base in 𝓝 (r,h,u), ∀ a : Fin 4, |p.1 * p.2.2 a| < 2*Real.pi := by
      rw [Filter.eventually_all]
      intro a
      have ht : ContinuousAt (fun p : Base => |p.1 * p.2.2 a|) (r,h,u) := by fun_prop
      exact ht.eventually (gt_mem_nhds (hu.2 a))
    filter_upwards [hv.eventually_ne hu.1,h₁] with p hp hq using Or.inr ⟨hp,hq⟩
  filter_upwards [ho] with p hp using coefficient_dir i j hp

lemma coefficient_s (i j : Fin 4) (hr : ContDiffAt ℝ ∞ R x) (hh : ContDiffAt ℝ ∞ H x)
    (hu : ContDiffAt ℝ ∞ U x) (hs : Safe (R x) (H x) (U x)) :
    ContDiffAt ℝ ∞ (fun y => coefficient i j (R y) (H y) (U y)) x :=
  (base_smooth i j hs).comp (f:=fun y => (R y,H y,U y))
    (g:=fun p : Base => coefficient i j p.1 p.2.1 p.2.2) x (hr.prodMk (hh.prodMk hu))

end ChargeLimit.VectorLoop
