import ChartDivision
import CoverMotion

/-!
# Each short piece of the actual probes is smooth and separated from the other support
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open Filter Topology MeasureTheory Real
open scoped ContDiff
open XuGap.MagneticMixedDerivatives947 (MagCoord)
variable {ρ : ℝ} {K : ℕ} {x y : MagCoord}

variable (a : Cover ρ)

def Cover.localProbe (a : Cover ρ) (K : ℕ) (t : ℝ) (x y : MagCoord) :=
  a.piece x y * unitProbe K t y

theorem unit_periodic (K : ℕ) (t : ℝ) : isPeriodic (unitProbe K t) := by
  intro y z
  unfold unitProbe shiftedPoint profile
  rw [show (y 0 + ↑(z 0)) * ↑K * (2*π) + t =
     y 0 * ↑K * (2*π) + t + (↑(z 0*(K:ℤ)):ℝ)*(2*π) by push_cast; ring,cos_add_int_mul_two_pi]

theorem probe_periodic (K : ℕ) (t : ℝ) (x : MagCoord) : isPeriodic (a.localProbe K t x) := by
  intro y z
  rw [Cover.localProbe,piece_periodic a x y z,unit_periodic K t y z]
  rfl

theorem local_smooth (K : ℕ) (t : ℝ) (x : MagCoord) : ContDiff ℝ ∞ (a.localProbe K t x) :=
  (piece_smooth a x).mul (profile_smooth.comp
    ((((contDiff_apply ℝ ℝ (0 : Fin 4)).mul contDiff_const).mul contDiff_const).add contDiff_const))

theorem local_range (K : ℕ) (t : ℝ) (h : x ∈ a.centers) (y : MagCoord) :
    0 ≤ a.localProbe K t x y ∧ a.localProbe K t x y ≤ 1 := by
  obtain ⟨b,c⟩ := piece_unit a x h y
  obtain ⟨d,e⟩ := profile_unit (y 0 * K * (2*π) + t)
  exact ⟨mul_nonneg b d,(mul_le_mul c e d zero_le_one).trans_eq (one_mul _)⟩

theorem local_lift {t : ℝ} (h : y ∈ tsupport (a.localProbe K t x)) :
    ∃! z, liftBox ρ x y z :=
  piece_short a (tsupport_mul_subset_left (f:=a.piece x) (g:=unitProbe K t) h)

theorem local_sum (K : ℕ) (t : ℝ) (y : MagCoord) :
    ∑ x ∈ a.centers, a.localProbe K t x y = unitProbe K t y := by
  simp only [Cover.localProbe,←sum_mul,piece_sum,one_mul]

def supportUnit (f : MagCoord → ℝ) :=
  closure (Set.Icc (0:MagCoord) 1 ∩ Function.support f)

theorem local_inside (K : ℕ) (t : ℝ) (x : MagCoord) :
    supportUnit (a.localProbe K t x) ⊆ supportUnit (unitProbe K t) := by
  apply closure_mono
  rintro y ⟨h,e⟩
  exact ⟨h,fun b => e (by rw [Cover.localProbe,show unitProbe K t y = 0 from b,mul_zero])⟩

theorem local_away (K : ℕ) (x y : MagCoord) :
    supportUnit (a.localProbe K 0 x) ×ˢ supportUnit (a.localProbe K π y) ⊆ offPeriods :=
  fun _ z => active_away K ⟨local_inside a K _ _ z.1,local_inside a K _ _ z.2⟩

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.unit_periodic
#print axioms XuGap.MagneticGrid.probe_periodic
#print axioms XuGap.MagneticGrid.local_smooth
#print axioms XuGap.MagneticGrid.local_range
#print axioms XuGap.MagneticGrid.local_lift
#print axioms XuGap.MagneticGrid.local_sum
#print axioms XuGap.MagneticGrid.local_inside
#print axioms XuGap.MagneticGrid.local_away
