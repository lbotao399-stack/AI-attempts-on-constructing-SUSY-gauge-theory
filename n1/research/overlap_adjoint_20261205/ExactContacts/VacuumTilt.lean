import ExactContacts.ActionShell
import ExactContacts.MagneticVacuum

/-!
# The common upper density and the two original vacuum divisors
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

attribute [local instance] linkProb

def weight (P : Bool) (β : ℝ) (U : Config n) :=
  if P then probe β 0 U else apWeight β U

def mass (P : Bool) (n : ℕ) [NeZero n] (β : ℝ) :=
  if P then (Magnetic.vacuum n β 0).re else ‖denominator (n:=n) β 0‖

theorem weight_nonneg (P : Bool) (β : ℝ) (U : Config n) : 0 ≤ weight P β U := by
  cases P
  · exact ap_positive _ _
  exact probe_nonneg β 0 U

theorem weight_continuous (b : Geometry) (P : Bool) (β : ℝ) :
    Continuous (weight (n:=b.n) P β) := by
  cases P
  · exact ap_continuous _ _
  exact probe_continuous b β le_rfl zero_le_one

theorem weight_int (b : Geometry) (P : Bool) (β : ℝ) : Integrable (weight P β) (linkMeasure b.n) :=
  (weight_continuous b P β).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem weight_bare (e : Even n) (P : Bool) (β : ℝ) (U : Config n) :
    weight P β U ≤ bare P β U := by
  cases P
  · change gaugeDensity β U * ‖vacuum U 0‖ ≤ gaugeDensity β U
    by_cases h : gaugeDensity β U = 0
    · simp [h]
    have a := ap_dominated e h
    rw [← ap_square e h,norm_pow] at a
    exact mul_le_of_le_one_right (density_nonneg _ _) (by nlinarith)
  change XuGap.MagneticGrid.twistedGauge β U * magnitude (deformed (Magnetic.overlap U) 0)
    ≤ Magnetic.gaugeDensity β U
  rw [gauge_eq,deformed_zero]
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  exact mul_le_of_le_one_right (Recon.Flux.density_nonneg _ _) (bounded_vacuum (magnetic_reachable h))

theorem weight_mass (b : Geometry) (P : Bool) (β : ℝ) :
    (∫ U, weight P β U ∂linkMeasure b.n) = mass P b.n β := by
  cases P
  · exact ap_integral b.even β
  exact (probe_value b β le_rfl zero_le_one).symm

theorem weight_shift (P : Bool) (β t : ℝ) (U : Config n) :
    Real.exp (t * deficit P U) * weight P β U =
      Real.exp t ^ (6*n^4) * weight P (β-t) U := by
  have h := bare_shift P β t U
  cases P
  · simp only [weight,Bool.false_eq_true,if_false,apWeight,←mul_assoc]
    exact congrArg (fun z => z * ‖vacuum U 0‖) h
  simp only [weight,if_true,probe,gauge_eq,←mul_assoc]
  exact congrArg (fun z => z * magnitude (deformed (Magnetic.overlap U) 0)) h

end ExactContacts.Curvature
