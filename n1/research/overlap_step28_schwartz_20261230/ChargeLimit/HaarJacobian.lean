import ChargeLimit.HaarSite

/-! One-link determinant smoothness and its logarithm in a translated chart. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.LocalHaar

open Haar (Links law Edge)
open TreeHaar (Free fill)
open Force (chord)
open Chart.Coordinates (distance)
variable {E : Type} [Fintype E] {N : ℕ+} {β r R s κ : ℝ} {c : SU2 → ℝ}

open Tree (Vec Mat)
open Chart (link)
open Chart.Coordinates (log ambient)
variable {x y : Links E} {u v : Space E} {a b d : ℝ}

open scoped ContDiff

def J (p : Mat × Vec) : ℝ := (linear p.1 p.2).det

lemma J_zero : J (1,0) = 1 := by
  simp [J,linear_zero,ContinuousLinearMap.det]

lemma J_smooth : ContDiffAt ℝ ∞ J (1,0) := by
  let T (p : Mat × Vec) := LinearMap.toMatrix' (linear p.1 p.2).toLinearMap
  have he : J = fun p => (T p).det := by
    funext p
    unfold T
    rw [LinearMap.det_toMatrix']
    rfl
  rw [he]
  refine LogDet.det_smooth fun i j => ?_
  exact (contDiff_apply ℝ ℝ i).contDiffAt.comp _
    (linear_smooth.clm_apply contDiffAt_const)

lemma value_one : value 1 0 = 1 := by
  rw [value,inv_one]
  change |J (1,0)| = _
  rw [J_zero,abs_one]

def siteLog (v : Vec) := Real.log (value (link v) v)

lemma site_zero : siteLog 0 = 0 := by rw [siteLog,Chart.link_zero,value_one,Real.log_one]

lemma site_smooth : ContDiffAt ℝ ∞ siteLog 0 := by
  let f (v : Vec) := (((link v)⁻¹).val,v)
  have hf : ContDiff ℝ ∞ f :=
    ((starL' ℝ).contDiff.comp (Chart.Bounds.links_all ∞)).prodMk contDiff_id
  have he : f 0 = (1,0) := by simp [f]
  have hh : ContDiffAt ℝ ∞ J (f 0) := by rw [he]; exact J_smooth
  have hp : J (f 0) ≠ 0 := by rw [he,J_zero]; exact one_ne_zero
  have hv : siteLog = fun v => Real.log (J (f v)) := by
    funext v
    rw [siteLog,value,Real.log_abs]
    rfl
  rw [hv]
  exact (hh.comp _ hf.contDiffAt).log hp

end ChargeLimit.LocalHaar
