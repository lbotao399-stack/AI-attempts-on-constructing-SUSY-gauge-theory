import SelectedSector.Smear
import XuGap.ShortBump
import XuGap.ApartRegions

/-! Real unit-mass probes at the two ordered equal-time sites.
Every support pair is spacelike already at finite resolution. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

open Metric

def probe (x : Momentum) (b : ContDiffBump (0:Momentum)) : OriginalRealCompactTest :=
  ⟨actualTestShift x (spacetimeBump b),actualTestShift_compact _ (spacetimeBump_compact b) x,
    fun y => by
      rw [actualTestShift_apply]
      exact Complex.conj_ofReal _⟩

theorem probe_mass (x : Momentum) (b : ContDiffBump (0:Momentum)) :
    (∫ y, (probe x b).val y) = 1 := by
  change (∫ y, actualTestShift x (spacetimeBump b) y) = _
  simp_rw [actualTestShift_apply]
  rw [integral_sub_right_eq_self]
  change (∫ y, (b.normed volume y : ℂ)) = _
  rw [integral_complex_ofReal,b.integral_normed,Complex.ofReal_one]

def narrow {r : ℝ} (hr : 0 < r) (k : ℕ) : ContDiffBump (0:Momentum) :=
  shortBump (show 0 < r/8 by positivity) k

theorem probe_local (x : Momentum) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    tsupport (probe x (narrow hr k)).val ⊆ closedBall x (r/8) :=
  actualGroundTestShift_support_radius _ x (shortBump_local (by positivity : 0 < r/8) k)

theorem spacelike (v : Spatial) (hv : ‖v‖ = 1) {r : ℝ} (hr : 0 < r) (k : ℕ) :
    apart (tsupport (probe (spaceVector ((-r/2) • v)) (narrow hr k)).val)
      (tsupport (probe (spaceVector ((r/2) • v)) (narrow hr k)).val) := by
  refine apart_mono (equal_time_balls (by rfl) ?_) (probe_local _ hr k) (probe_local _ hr k)
  rw [←map_sub,spaceVector_norm,←sub_smul,norm_smul,hv,mul_one,Real.norm_eq_abs,
    show -r / 2 - r / 2 = -r by ring,abs_neg,abs_of_pos hr]
  linarith

def density (b : ContDiffBump (0:Momentum)) (z : Momentum × Momentum) : ℝ :=
  b.normed volume z.1 * b.normed volume z.2

theorem density_nonneg (b : ContDiffBump (0:Momentum)) (z : Momentum × Momentum) :
    0 ≤ density b z := mul_nonneg (b.nonneg_normed _) (b.nonneg_normed _)

theorem density_mass (b : ContDiffBump (0:Momentum)) :
    (∫ z, density b z ∂volume.prod volume) = 1 := by
  unfold density
  rw [integral_prod_mul,b.integral_normed,one_mul]

theorem density_ball (b : ContDiffBump (0:Momentum)) (z : Momentum × Momentum)
    (h : density b z ≠ 0) : dist z 0 < b.rOut := by
  have hx : z.1 ∈ Function.support (b.normed volume) :=
    left_ne_zero_of_mul h
  have hy : z.2 ∈ Function.support (b.normed volume) :=
    right_ne_zero_of_mul h
  rw [b.support_normed_eq,mem_ball,dist_zero_right] at hx hy
  rw [dist_zero_right,Prod.norm_def]
  exact max_lt hx hy

#print axioms XuGap.SelectedSector.probe
#print axioms XuGap.SelectedSector.probe_mass
#print axioms XuGap.SelectedSector.narrow
#print axioms XuGap.SelectedSector.probe_local
#print axioms XuGap.SelectedSector.spacelike
#print axioms XuGap.SelectedSector.density
#print axioms XuGap.SelectedSector.density_nonneg
#print axioms XuGap.SelectedSector.density_mass
#print axioms XuGap.SelectedSector.density_ball
end XuGap.SelectedSector
