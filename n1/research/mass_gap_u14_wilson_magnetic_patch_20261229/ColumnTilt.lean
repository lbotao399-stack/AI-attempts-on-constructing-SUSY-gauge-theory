import WilsonPatch.ColumnPrice
import WilsonPatch.ThermalWindow

/-!
# Energy tilting for the original positive columns, including vanishing occupation factors
-/
noncomputable section
namespace XuGap.MagneticGrid.WilsonPatch
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1550000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 190000
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 (Config Site Link linkMeasure)
open XuGap.ActualNativePhysicalSignMatrix (FullIndex)
variable {S : MagneticScales}
local instance (a : Micro S) : NeZero a.side := ⟨(micro_side a).ne'⟩
local instance (n : ℕ) : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
variable {b : Micro S} {n M : ℕ} [NeZero n] {p : PatchChoice} {K D B β r t : ℝ}
open Real (exp log)



def action (A : Config n) := wilsonEnergy (magneticTwist n) A

theorem action_nonneg (A : Config n) : 0 ≤ action A := energy_pos _ _

theorem action_cont (n : ℕ) [NeZero n] : Continuous (action (n:=n)) := energy_cont _

theorem twisted_tilt (a b : ℝ) (A : Config n) :
    twistedGauge a A =
      twistedGauge b A * (baseline a n / baseline b n) * exp ((b-a)*action A) := by
  have h := tilt (magneticTwist n) a b A
  rw [reduced,reduced,magnetic_density,magnetic_density] at h
  have u := (div_eq_iff (baseline_pos a n).ne').mp h
  rw [u,action]
  ring

def share (z : Column b) (s : Set (Config b.side)) :=
  (∫ A in s, z.density A ∂linkMeasure b.side) / z.integral

theorem share_nonneg (z : Column b) (s : Set (Config b.side)) : 0 ≤ share z s :=
  div_nonneg (integral_nonneg (density_nonneg z)) (integral_nonneg (density_nonneg z))

theorem tilt_price (z : Column b) (g : 0 ≤ β)
    {s : Set (Config b.side)} (m : MeasurableSet s)
    (h : ∀ A ∈ s, (β-b.β)*action A ≤ t) :
    (∫ A in s, z.density A ∂linkMeasure b.side) ≤
      baseline b.β b.side * (exp t * polarGain β b.side) * z.scale := by
  obtain ⟨c⟩ := constant_exists
  have f := (density_integrable z).indicator m
  have k := (z.bound 1).1.trans (z.bound 1).2
  have w := baseline_pos β b.side
  have a := div_pos (baseline_pos b.β b.side) w
  have v := mul_nonneg (mul_pos a (Real.exp_pos t)).le k
  rw [←integral_indicator m]
  apply le_trans (magnetic_price c g f v ?_)
  · apply le_of_eq
    field_simp [w.ne']
    ring
  intro A
  by_cases p : A ∈ s
  · rw [Set.indicator_of_mem p,Column.density,twisted_tilt b.β β,
      mul_assoc (twistedGauge β A),mul_assoc (twistedGauge β A)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h A p)) a.le)
      (z.bound A).2 (z.bound A).1 (mul_pos a (Real.exp_pos t)).le) (gauge_positive _ _)
  rw [Set.indicator_of_not_mem p]
  exact mul_nonneg (gauge_positive _ _) v

#print axioms XuGap.MagneticGrid.WilsonPatch.action
#print axioms XuGap.MagneticGrid.WilsonPatch.action_nonneg
#print axioms XuGap.MagneticGrid.WilsonPatch.action_cont
#print axioms XuGap.MagneticGrid.WilsonPatch.twisted_tilt
#print axioms XuGap.MagneticGrid.WilsonPatch.share
#print axioms XuGap.MagneticGrid.WilsonPatch.share_nonneg
#print axioms XuGap.MagneticGrid.WilsonPatch.tilt_price

end XuGap.MagneticGrid.WilsonPatch
