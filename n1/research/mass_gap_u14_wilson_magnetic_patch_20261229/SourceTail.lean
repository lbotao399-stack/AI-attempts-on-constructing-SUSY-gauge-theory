import WilsonPatch.Dominance

/-!
# Suppression before cancellation in both original mixed and vacuum integrals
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



open XuGap.MagneticMixedDerivatives947 (MagCoord)
open XuGap.MagneticFock947
variable {f g : MagCoord → ℝ} {s : Set (Config b.side)}

def negligible (p : PatchChoice) (b : Micro S) (s : Set (Config b.side)) : Prop :=
  (∫ U in s, ‖pfDensity b U‖ ∂linkMeasure b.side) ≤ exp (-(b.side:ℝ)^4)*b.vac.integral ∧
  ∀ f g : Site b.side → ℝ, unitTest f → unitTest g →
    (∫ U in s, ‖sourceDensity b f g U‖ ∂linkMeasure b.side) ≤
      exp (-(b.side:ℝ)^4)*(b.pair (3^p.j)).integral

theorem variation_tail (e : Even b.side) (m : 0 < M)
    (a : fineTime p M b.side) (q : b.β ≤ B*(b.side:ℝ)^2)
    (t : 2 ≤ b.side) (z : MeasurableSet s)
    (h : ∀ A ∈ s, action A ≤ thresholdEnergy (commonCost p M B) b.side) :
    negligible p b s := by
  have x := vacuum_budget (b:=b) (p:=p) m a q
  have y := pair_budget (b:=b) (p:=p) m a q
  constructor
  · have r (U) : ‖pfDensity b U‖ = b.vac.density U := by
      rw [pf_density b e,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (density_nonneg _ _)]
    simp_rw [r]
    exact dominated_tilt x b.vac le_rfl t z h
  intro f g i j
  simp_rw [absolute_density e i j]
  exact dominated_tilt y (absoluteColumn b f g i j) le_rfl t z h

def rawSource (b : Micro S) (f g : MagCoord → ℝ) (s : Set (Config b.side)) :=
  ∫ U in s, sourceDensity b (testAt b.side f) (testAt b.side g) U ∂linkMeasure b.side

theorem normalized_tail (a : negligible p b s) (x : unitTest (testAt b.side f))
    (y : unitTest (testAt b.side g)) :
    ‖rawSource b f g s / (b.vac.integral:ℂ)‖ ≤ exp (-(b.side:ℝ)^4) * b.quotient (3^p.j) := by
  have h : 0 ≤ b.vac.integral := integral_nonneg (density_nonneg _)
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,Micro.quotient,←mul_div_assoc]
  exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans (a.2 _ _ x y)) h

#print axioms XuGap.MagneticGrid.WilsonPatch.negligible
#print axioms XuGap.MagneticGrid.WilsonPatch.variation_tail
#print axioms XuGap.MagneticGrid.WilsonPatch.rawSource
#print axioms XuGap.MagneticGrid.WilsonPatch.normalized_tail

end XuGap.MagneticGrid.WilsonPatch
