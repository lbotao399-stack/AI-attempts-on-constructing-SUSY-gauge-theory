import LocalBounds.Continuum
/-! A normalized time test and its ordinary spatial cut are chosen
independently of the fields, the generator and the word states. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate ContDiff
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 165000
set_option maxRecDepth 5000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {φ : Fields m hookTests Λ} {C : Currents φ} {A B : Ops D}
    {r : ℝ}

def Compose.wardBump (r : ℝ) (hr : 0 < r) : ContDiffBump (0 : ℝ) :=
  ⟨r/2,r,by positivity,by linarith⟩

def Compose.wardTime (r : ℝ) (hr : 0 < r) : ℝ → ℝ :=
  (wardBump r hr).normed volume

def Compose.wardTest (r : ℝ) (hr : 0 < r) : Hook.S :=
  Hook.mk (fun x => wardTime r hr (x 0))
    ((wardBump r hr).contDiff_normed.comp (contDiff_apply ℝ ℝ 0))

theorem Compose.ward_support (hr : 0 < r) {R : ℝ} (hR : r ≤ R) :
    Function.support (wardTime r hr) ⊆ Set.Icc (-R) R := by
  intro x hx
  rw [wardTime,ContDiffBump.support_normed_eq,Metric.mem_ball,dist_zero_right,
    Real.norm_eq_abs] at hx
  exact abs_le.mp (le_trans (le_of_lt hx) hR)

theorem Compose.ward_compact (hr : 0 < r) {R : ℝ} (hR : r ≤ R) :
    HasCompactSupport (Hook.χ R * wardTest r hr).val := by
  have hpos := hr.trans_le hR
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Hook.X) (3*R)) ?_
  intro x hx
  change Hook.ev x (Hook.χ R * wardTest r hr) ≠ 0 at hx
  rw [map_mul,mul_ne_zero_iff] at hx
  have ht : |x 0| ≤ R :=
    abs_le.mpr (ward_support hr hR (show x 0 ∈ Function.support (wardTime r hr) from hx.2))
  have hs : ‖Hook.spatial x‖ < 3*R :=
    lt_of_not_ge fun h => hx.1 (Hook.cutoff_zero hpos h)
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  cases i using Fin.cases with
  | zero => rw [Real.norm_eq_abs]; linarith
  | succ j => exact (PiLp.norm_apply_le (Hook.spatial x) j).trans hs.le

#print axioms XuGap.Compose.ward_support
#print axioms XuGap.Compose.ward_compact
end XuGap
