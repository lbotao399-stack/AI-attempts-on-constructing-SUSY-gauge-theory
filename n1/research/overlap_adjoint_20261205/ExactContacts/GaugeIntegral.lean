import ExactContacts.MagneticStrip

/-!
# Pure gauge mass in both boundary conditions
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

theorem ap_integral_upper (n : ℕ) [NeZero n] (d : 0 ≤ β) (e : R^2 = β+1) :
    (∫ A, gaugeDensity β A ∂linkMeasure n) ≤
      (Real.exp β * Real.exp 2)^(6*n^4) * faceAverage R ^ (3*(n-1)*n^3) := by
  have a := (gaugeDensity_continuous (n:=n) β).integrable_of_hasCompactSupport
    (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have b := (timeProduct_continuous (strips n) R).integrable_of_hasCompactSupport
    (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have k := integral_mono a (b.const_mul _) (ap_majorant d e)
  rwa [integral_const_mul,time_average R (Finset.Subset.refl _),strip_count] at k

theorem magnetic_integral_upper (n : ℕ) [NeZero n] (d : 0 ≤ β) (e : R^2 = β+1) :
    (∫ A, Magnetic.gaugeDensity β A ∂linkMeasure n) ≤
      (Real.exp β * Real.exp 2)^(6*n^4) * faceAverage R ^ (3*(n-1)*n^3) := by
  have a := (LatticeDag.Periodic.gaugeDensity_continuous (n:=n) β).integrable_of_hasCompactSupport
    (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have b := (timeProduct_continuous (strips n) R).integrable_of_hasCompactSupport
    (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
  have c := ((shift_preserving n).integrable_comp b.aestronglyMeasurable).mpr b
  change Integrable (fun A => timeProduct (strips n) R (shiftLinks n A)) _ at c
  simp only [shift_eq] at c
  have k := integral_mono a (c.const_mul _) (magnetic_majorant d e)
  rwa [integral_const_mul,strip_integral] at k

end ExactContacts.Radial
