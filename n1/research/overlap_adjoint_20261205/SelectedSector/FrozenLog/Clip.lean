import FrozenLog.Length

/-! The radial multiplier respects both cutoff endpoints and acts on the whole color triple. Its support lies in the closed ball of twice the frozen radius. -/
namespace XuGap.FrozenLog
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1GaugeAdmissionU01
open ActualNativeCurvatureChord851 (chord)
open PatchGap (rot coord)
open HeldChart (link lie logarithm)
open Filter Topology
open scoped Matrix.Norms.Operator ContDiff

variable {a b : Fin 3 → ℝ} {c t : ℝ}
variable (p : Profile)

def clip (c : ℝ) (a : Fin 3 → ℝ) := p.χ (square a / c^2) • a

theorem smooth_clip (c : ℝ) : ContDiff ℝ ∞ (clip p c) :=
  (p.smooth.comp (smooth_square.div_const _)).smul contDiff_id

theorem clip_inside (hc : 0 < c) (h : square a ≤ c^2) : clip p c a = a := by
  have d := div_nonneg (square_nn a) (sq_nonneg c)
  rw [clip,p.active _ d ((div_le_one (by positivity)).mpr h),one_smul]

theorem clip_outside (hc : 0 < c) (h : (2*c)^2 ≤ square a) : clip p c a = 0 := by
  have q : 4 ≤ square a/c^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
  rw [clip,p.zero _ q,zero_smul]

theorem clip_bound (hc : 0 < c) (a : Fin 3 → ℝ) :
    ‖clip p c a‖ ≤ 2*c := by
  by_cases h : (2*c)^2 ≤ square a
  · rw [clip_outside p hc h,norm_zero]
    positivity
  rw [clip,norm_smul,Real.norm_eq_abs,abs_of_nonneg (p.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (p.one _)).trans
    (of_square (by positivity) (le_of_not_ge h))

theorem tail (hc : 0 < c) (h : 2*c < ‖a‖) : clip p c =ᶠ[𝓝 a] fun _ => 0 := by
  filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with x hx
  exact clip_outside p hc ((pow_le_pow_left₀ (by positivity) (le_of_lt hx) 2).trans (norm_square _))

def radial (c t : ℝ) (a : Fin 3 → ℝ) := t • clip p c (t⁻¹ • a)

theorem formula (ht : 0 < t) (c : ℝ) (a : Fin 3 → ℝ) :
    radial p c t a = p.χ (square a/(c*t)^2) • a := by
  rw [radial,clip,ratio,smul_comm t,smul_inv_smul₀ ht.ne']

theorem radial_inside (ht : 0 < t) (hc : 0 < c) (h : square a ≤ (c*t)^2) :
    radial p c t a = a := by
  rw [formula p ht]
  exact clip_inside p (mul_pos hc ht) h

theorem radial_outside (ht : 0 < t) (hc : 0 < c) (h : (2*(c*t))^2 ≤ square a) :
    radial p c t a = 0 := by
  rw [formula p ht]
  exact clip_outside p (mul_pos hc ht) h

end
end XuGap.FrozenLog
#print axioms XuGap.FrozenLog.clip
#print axioms XuGap.FrozenLog.smooth_clip
#print axioms XuGap.FrozenLog.clip_inside
#print axioms XuGap.FrozenLog.clip_outside
#print axioms XuGap.FrozenLog.clip_bound
#print axioms XuGap.FrozenLog.tail
#print axioms XuGap.FrozenLog.radial
#print axioms XuGap.FrozenLog.formula
#print axioms XuGap.FrozenLog.radial_inside
#print axioms XuGap.FrozenLog.radial_outside
