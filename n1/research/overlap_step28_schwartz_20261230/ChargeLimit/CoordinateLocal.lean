import ChargeLimit.CoordinateProbe

/-! The ordered Pauli chart has a real analytic inverse in the three measured entries. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Coordinates
open Tree (Vec Mat)
variable {g h : SU2} {u v : Vec}

open scoped ContDiff

def param (v : Vec) := probe (link v).val

@[simp] lemma base : param 0 = 0 := by rw [param,link_zero]; exact unity

lemma smooth : ContDiff ℝ ω param := probe.contDiff.comp (Bounds.links_all ω)

lemma velocity (v : Vec) : HasDerivAt (fun t : ℝ => param (t • v)) v 0 := by
  have h := probe.hasFDerivAt.comp_hasDerivAt 0 (Tree.realize v).matrix
  change HasDerivAt _ (probe (Tree.gen v)) _ at h
  rw [gen] at h
  simp only [param,scaled]
  exact h

lemma linear : HasFDerivAt param ((ContinuousLinearEquiv.refl ℝ Vec) : Vec →L[ℝ] Vec) 0 := by
  have h := (smooth.differentiable (by simp) (0:Vec)).hasFDerivAt
  have he : fderiv ℝ param 0 = (ContinuousLinearEquiv.refl ℝ Vec : Vec →L[ℝ] Vec) := by
    apply ContinuousLinearMap.ext
    intro v
    have hp : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa only [one_smul] using (hasDerivAt_id' (0:ℝ)).smul_const v
    have hd : HasFDerivAt param (fderiv ℝ param 0) ((0:ℝ) • v) := by rwa [zero_smul]
    have he' : HasDerivAt (fun t : ℝ => param (t • v)) (fderiv ℝ param 0 v) 0 :=
      HasFDerivAt.comp_hasDerivAt (f:=fun t : ℝ => t • v) (l:=param) (l':=fderiv ℝ param 0) 0 hd hp
    exact he'.unique (velocity v)
  rwa [← he]

def back := smooth.contDiffAt.localInverse linear (by simp)

lemma analytic : ContDiffAt ℝ ω back 0 := by
  have h := smooth.contDiffAt.to_localInverse linear (by simp)
  rw [base] at h
  exact h

@[simp] lemma zero : back 0 = 0 := by
  have h := smooth.contDiffAt.localInverse_apply_image linear (by simp)
  rw [base] at h
  exact h

lemma left : ∀ᶠ v in 𝓝 (0:Vec), back (param v) = v :=
  (smooth.contDiffAt.hasStrictFDerivAt' linear (by simp)).eventually_left_inverse

lemma right : ∀ᶠ v in 𝓝 (0:Vec), param (back v) = v := by
  have h := (smooth.contDiffAt.hasStrictFDerivAt' linear (by simp)).eventually_right_inverse
  rw [base] at h
  exact h

end Coordinates

end ChargeLimit.Chart
