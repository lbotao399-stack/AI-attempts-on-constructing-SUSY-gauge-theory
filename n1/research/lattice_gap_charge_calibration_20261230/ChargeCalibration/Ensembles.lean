import ChargeCalibration.Insertion

namespace ChargeCalibration
open MeasureTheory LatticeGap LatticeDag LatticeDag.Energy
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1SourceWellDefinedU01
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1GaugeContinuityU01

variable (n : ℕ) [NeZero n]

noncomputable def plain (U : Config n) : Squares n := plaquette U

noncomputable def twisted (U : Config n) : Squares n :=
  fun x => plaquette (Magnetic.lift U) (Magnetic.embed x)

noncomputable def plainValue (β : ℝ) := (denominator (n := n) β 0).re
noncomputable def twistedValue (β : ℝ) := (Magnetic.vacuum n β 0).re

noncomputable def plainInsertion := inserted (plain n) (fun U => vacuum U 0)
noncomputable def twistedInsertion := inserted (twisted n) (fun U => Magnetic.berezin U 0 1)

theorem plain_derivative (β : ℝ) :
    HasDerivAt (plainValue n) (count n * plainValue n β - plainInsertion n β) β := by
  have hB : Integrable (fun U : Config n => (gaugeDensity 0 U : ℂ) * vacuum U 0)
      (linkMeasure n) := by
    simpa only [fieldWord_empty] using
      actual_weighted_word_integrable 0 0 0 (fun (_ : Config n) (j : Fin 0) => Fin.elim0 j)
        continuous_const (fun U h => actual_slack_admitted 0 U h)
  exact insertion_formula (plain n) (fun U => vacuum U 0)
    (fun x μ ν => plaquette_continuous x μ ν) hB β

theorem twisted_derivative (β : ℝ) :
    HasDerivAt (twistedValue n) (count n * twistedValue n β - twistedInsertion n β) β := by
  letI : IsFiniteMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
  have hB : Integrable (fun U : Config n =>
      (Magnetic.gaugeDensity 0 U : ℂ) * Magnetic.berezin U 0 1) (linkMeasure n) :=
    (Periodic.berezin_continuous 0 0 1).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact insertion_formula (twisted n) (fun U => Magnetic.berezin U 0 1)
    (fun x μ ν => (plaquette_continuous (Magnetic.embed x) μ ν).comp
      Periodic.lift_continuous) hB β

/-- The twisted insertion is divided by A, as in the functional w_P.
Neither term divides by P, including at a zero of the numerator. -/
noncomputable def bracket (β : ℝ) : ℝ :=
  twistedInsertion n β / plainValue n β - ratio n β * (plainInsertion n β / plainValue n β)

theorem ratio_derivative (β : ℝ) (h : plainValue n β ≠ 0) :
    HasDerivAt (ratio n) (-bracket n β) β := by
  apply ((twisted_derivative n β).div (plain_derivative n β) h).congr_deriv
  unfold bracket
  change _ = -(twistedInsertion n β / plainValue n β -
    twistedValue n β / plainValue n β * (plainInsertion n β / plainValue n β))
  field_simp
  ring

end ChargeCalibration

#print axioms ChargeCalibration.plain_derivative
#print axioms ChargeCalibration.twisted_derivative
#print axioms ChargeCalibration.ratio_derivative
