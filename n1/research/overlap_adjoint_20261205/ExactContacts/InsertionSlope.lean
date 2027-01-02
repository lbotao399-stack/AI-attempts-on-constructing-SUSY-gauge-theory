import ExactContacts.SlotSlope

/-!
# Pointwise prices retain the full gauge density
-/

noncomputable section
open scoped ComplexConjugate
open Filter Topology Set Metric
namespace ExactContacts.Radial

open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open MeasureTheory XuGap.MagneticGrid Marked
variable {R β : ℝ} {u : SU2}
open LatticeMove (plaq)
open XuGap.ActualU1WilsonFrameU01 (advancePerm)
attribute [local instance] linkProb
variable {n : ℕ} [NeZero n] {l j : Link n} {s : Finset (Link n)}
open LatticeGap
variable {K : ℝ}
variable {U V : Config n} {r ρ a c L : ℝ}
open XuGap.OriginalMeasure XuGap.WardGram
variable {m : ℝ} {x y : Point n}

theorem time_empty_value (b : Geometry) {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    (p : 0 ≤ m) (q : m ≤ 1) :
    Occupied.gaussian (Magnetic.majorana U m) 1 =
      (magnitude (deformed (Magnetic.overlap U) m) : ℂ) := by
  rw [Magnetic.majorana,←deform_eq]
  rcases p.eq_or_lt with z|z
  · rw [←z,deformed_zero]
    exact empty_value b h
  exact mass_value b h z q

theorem time_marked_value (b : Geometry) {U : Config b.n} (h : Magnetic.gaugeDensity β U ≠ 0)
    {x y : Point b.n} (d : x ≠ y) (p : 0 ≤ m) (q : m ≤ 1) :
    Occupied.gaussian (Magnetic.majorana U m) (mark x * mark y) =
      (magnitude (switched (deformed (Magnetic.overlap U) m) (rowSet (doubleRows x y))) : ℂ) := by
  rw [Magnetic.majorana,←deform_eq]
  exact switched_reading b h d p q

theorem probe_slope (b : Geometry) (β : ℝ) (U : Config b.n) (p : 0 ≤ m) (q : m ≤ 1) :
    |probe β m U - probe β 0 U| ≤
      Magnetic.gaugeDensity β U * (Real.exp 1 * ↑(slotCount b.n) * m) := by
  rw [probe,probe,←mul_sub,abs_mul,abs_of_nonneg (gauge_positive β U),gauge_eq]
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  have a := time_empty h p q
  rw [time_empty_value b h p q,time_empty_value b h le_rfl zero_le_one,
    ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at a
  exact mul_le_mul_of_nonneg_left a (Recon.Flux.density_nonneg _ _)

theorem entry_slope (b : Geometry) (β : ℝ) (U : Config b.n) (x y : Point b.n)
    (p : 0 ≤ m) (q : m ≤ 1) :
    |massiveEntry β m x y U - massiveEntry β 0 x y U| ≤
      Magnetic.gaugeDensity β U * (4*(Real.exp 1 * ↑(slotCount b.n) * m)) := by
  have k := Recon.Flux.density_nonneg β U
  rw [massiveEntry,massiveEntry,gauge_eq]
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  split
  · rw [sub_self,abs_zero]; positivity
  next d =>
    have a := time_marked x y h p q
    rw [time_marked_value b h d p q,time_marked_value b h d le_rfl zero_le_one,
      ←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at a
    rw [←mul_sub,abs_mul,abs_of_nonneg k]
    exact mul_le_mul_of_nonneg_left a k

end ExactContacts.Radial
