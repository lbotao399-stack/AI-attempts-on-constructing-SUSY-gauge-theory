import ChargeLimit.ChartSquare

/-! Directional first and second derivatives of a scalar function and their evaluation on affine lines. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {x u v : E} {f : E → ℝ}

def hessian (f : E → ℝ) (x : E) := fderiv ℝ (fderiv ℝ f) x
def diag (f : E → ℝ) (x u : E) := hessian f x u u
def line (x u : E) (t : ℝ) := x + t • u

@[simp] lemma start (x u : E) : line x u 0 = x := by simp [line]

lemma deriv_line (x u : E) (t : ℝ) : HasDerivAt (line x u) u t := by
  have h := ((hasDerivAt_id' t).smul_const u).const_add x
  rw [one_smul] at h
  exact h

lemma smooth_line (x u : E) : ContDiff ℝ 2 (line x u) := by unfold line; fun_prop

lemma first (h : ContDiffAt ℝ 2 f (line x u t)) :
    HasDerivAt (fun s => f (line x u s)) (fderiv ℝ f (line x u t) u) t :=
  (h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (deriv_line x u t)

lemma one (h : ContDiffAt ℝ 2 f x) : ContDiffAt ℝ 1 (fderiv ℝ f) x :=
  h.fderiv_right (by norm_num)

lemma second (h : ContDiffAt ℝ 2 f (line x u t)) (v : E) :
    HasDerivAt (fun s => fderiv ℝ f (line x u s) v) (hessian f (line x u t) u v) t := by
  have h1 := ((one h).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (deriv_line x u t)
  simpa only [hessian,Function.comp_apply,map_zero,add_zero] using
    h1.clm_apply (hasDerivAt_const t v)

lemma along (h : ContDiffAt ℝ 2 f x) (u : E) :
    iteratedDeriv 2 (fun t => f (line x u t)) 0 = diag f x u := by
  have he : _root_.deriv (fun s => f (line x u s)) =ᶠ[𝓝 0] fun t => fderiv ℝ f (line x u t) u := by
    have ht : Tendsto (line x u) (𝓝 0) (𝓝 x) := by
      simpa only [start] using (smooth_line x u).continuous.tendsto 0
    exact (ht.eventually (h.eventually (by norm_num))).mono fun _ ht => (first ht).deriv
  have hd := second (x:=x) (u:=u) (t:=0) (f:=f) (by rwa [start]) u
  rw [start] at hd
  rw [show 2 = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,he.deriv_eq]
  exact hd.deriv

lemma continuous_hessian (h : ContDiffAt ℝ 2 f x) : ContinuousAt (hessian f) x :=
  ((one h).fderiv_right (m:=0) (by norm_num)).continuousAt

end ChargeLimit.Chart
