import OrderedMass.Mix
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Analytic half powers for the physical contact convention at nonzero mass. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Polynomial MeasureTheory LatticeGap XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Compact
variable {n : ℕ} [NeZero n]
open Metric
variable {R : ℝ} {A B : ℂ → Config n → Obs n}
open Filter Topology
variable {b : ℝ}

def half (b : ℝ) (j : ℤ) (s : ℂ) : ℂ := (1 - s * b) ^ ((1 / 2 : ℂ) * j)

theorem half_zero (b : ℝ) (j : ℤ) : half b j 0 = 1 := by simp [half]

theorem half_real (j : ℤ) (t : ℝ) (hb : t*b ≤ 1) :
    half b j t = ((Real.sqrt (1-t*b) ^ j : ℝ) : ℂ) := by
  rw [half, Complex.cpow_mul_int, Complex.ofReal_zpow, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (sub_nonneg.mpr hb)]
  push_cast
  rfl

theorem half_regular (hb : 0 ≤ b) (hr : R*b < 1) (j : ℤ) :
    DiffContOnCl ℂ (half b j) (ball 0 R) := by
  have hd : Differentiable ℂ (fun s : ℂ => 1 - s * (b:ℂ)) := by fun_prop
  refine (hd.differentiableOn.cpow_const ?_).diffContOnCl
  intro s hs
  apply Complex.mem_slitPlane_iff.mpr
  left
  rw [Complex.sub_re, Complex.one_re]
  have hz := mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hs)
  apply sub_pos.mpr
  refine (Complex.re_le_norm _).trans_lt ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb]
  exact (mul_le_mul_of_nonneg_right hz hb).trans_lt hr

theorem half_term (hb : 0 ≤ b) (hr : R*b < 1) (j : ℤ)
    (p : ℂ[X]) {V : Config n → Obs n} (hv : V ∈ Good n) :
    (fun s : ℂ => (p.eval s * half b j s) • V) ∈ mix n R :=
  term (p.differentiable.diffContOnCl.smul (half_regular hb hr j)) hv

theorem bare_tends (tr : Trajectory) (i : ℕ) : Tendsto (tr.m i) atTop (𝓝 0) := by
  have hb : Tendsto (fun N => tr.m i N / tr.a N) atTop (𝓝 0) := by
    simpa using tr.m_lim i 0
  have h := hb.mul tr.a_lim
  simpa only [div_mul_cancel₀ _ (tr.a_pos _).ne', zero_mul] using h

theorem half_domain (tr : Trajectory) (i : ℕ) (R : ℝ) :
    ∀ᶠ N in atTop, R * tr.m i N < 1 :=
  ((bare_tends tr i).const_mul R).eventually (gt_mem_nhds (by simp))

#print axioms OrderedMass.half
#print axioms OrderedMass.half_zero
#print axioms OrderedMass.half_real
#print axioms OrderedMass.half_regular
#print axioms OrderedMass.half_term
#print axioms OrderedMass.bare_tends
#print axioms OrderedMass.half_domain

end OrderedMass
end
