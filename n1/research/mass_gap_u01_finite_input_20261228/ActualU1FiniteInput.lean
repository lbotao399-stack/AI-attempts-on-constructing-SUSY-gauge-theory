import XuGap.ActualFiniteBerezinU01
import XuGap.ActualMicroscopicRowsU01

/-!
The concrete finite-input namespace for the eventual
XuGap.ActualLatticeMassGapStatement. This is U01 only; it does not define the
unconditional final proposition, and does not assume its remaining suppliers.
All later U1 source limits must refer to the stage, requests and functionals
defined here, not an independent model or an arbitrary vacuum denominator.
-/
namespace XuGap
noncomputable section
open MeasureTheory
open ActualFiniteSU2OverlapU01

/-- The actual selected equal-sided all-four-AP finite regulator input
for Xu's U1 construction, with canonical Haar and the exact massless
overlap conventions in its defining module. -/
abbrev ActualU1FiniteRegulator := FixedRegulator

/-- A literal source request at a single actual U1 cutoff. All physical
ordered labels and gauge-dependent rows remain available. -/
structure ActualU1FiniteSourceRequest (r : ActualU1FiniteRegulator) where
  degree : ℕ
  rows : r.gaugeConfig → Fin degree → r.slots → ℂ

def actualU1VacuumDenominator (r : ActualU1FiniteRegulator) : ℂ :=
  r.originalDenominator

def actualU1SourceNumerator (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) : ℂ :=
  r.originalNumerator q.degree q.rows

def actualU1SourceFunctional (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) : ℂ :=
  actualU1SourceNumerator r q / actualU1VacuumDenominator r

/-- The sequence type for actual U1 finite stages. No convergence, common
volume identity, RG, normalization positivity or continuum data assumed here. -/
abbrev ActualU1FiniteStages := ℕ → ActualU1FiniteRegulator

def actualU1CutoffSource (stages : ActualU1FiniteStages) (j : ℕ)
    (q : ActualU1FiniteSourceRequest (stages j)) : ℂ :=
  actualU1SourceFunctional (stages j) q

theorem actualU1_finite_source_literal (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) :
    actualU1SourceFunctional r q = r.originalExpectation q.degree q.rows := rfl

/-- Actual denominator expanded in the full original Grassmann variables.
This is a single product-Haar vacuum, not a quotient of a conditional fit. -/
theorem actualU1_denominator_expanded (r : ActualU1FiniteRegulator) :
    actualU1VacuumDenominator r =
      ∫ U : r.gaugeConfig, (gaugeDensity r.beta U:ℂ) *
        ActualFiniteBerezinU01.expandedWord (slotCount r.geometry.n) 0
          (orderedMatrix (majoranaMatrix U masslessTuning)) (fun j => Fin.elim0 j)
        ∂linkMeasure r.geometry.n := by
  simp only [actualU1VacuumDenominator,FixedRegulator.originalDenominator,
    denominator,vacuum,pfaffianOrdered,ActualFiniteBerezinU01.ordered_eq_expanded]

/-- Exact source expansion for every future finite-stage U1 source request.
The original literal vacuum remains the denominator regardless of k or rows. -/
theorem actualU1_numerator_expanded (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) :
    actualU1SourceNumerator r q =
      ∫ U : r.gaugeConfig, (gaugeDensity r.beta U:ℂ) *
        ActualFiniteBerezinU01.expandedWord (slotCount r.geometry.n) q.degree
          (orderedMatrix (majoranaMatrix U masslessTuning))
          (fun j i => q.rows U j ((slotOrder r.geometry.n).symm i))
        ∂linkMeasure r.geometry.n := by
  simp only [actualU1SourceNumerator,FixedRegulator.originalNumerator,
    numerator,fieldWord,ActualFiniteBerezinU01.ordered_eq_expanded]

theorem actualU1_source_quotient_expanded (r : ActualU1FiniteRegulator)
    (q : ActualU1FiniteSourceRequest r) :
    actualU1SourceFunctional r q =
      (∫ U : r.gaugeConfig, (gaugeDensity r.beta U:ℂ) *
        ActualFiniteBerezinU01.expandedWord (slotCount r.geometry.n) q.degree
          (orderedMatrix (majoranaMatrix U masslessTuning))
          (fun j i => q.rows U j ((slotOrder r.geometry.n).symm i))
        ∂linkMeasure r.geometry.n) /
      (∫ U : r.gaugeConfig, (gaugeDensity r.beta U:ℂ) *
        ActualFiniteBerezinU01.expandedWord (slotCount r.geometry.n) 0
          (orderedMatrix (majoranaMatrix U masslessTuning)) (fun j => Fin.elim0 j)
        ∂linkMeasure r.geometry.n) := by
  rw [actualU1SourceFunctional,actualU1_numerator_expanded,actualU1_denominator_expanded]

def actualU1EmptyRequest (r : ActualU1FiniteRegulator) : ActualU1FiniteSourceRequest r :=
  ⟨0,fun _ j => Fin.elim0 j⟩

theorem actualU1_empty_word_original_vacuum (r : ActualU1FiniteRegulator) :
    actualU1SourceNumerator r (actualU1EmptyRequest r)=actualU1VacuumDenominator r :=
  fixed_source_vacuum r

theorem actualU1_cutoff_source_literal (stages : ActualU1FiniteStages) (j : ℕ)
    (q : ActualU1FiniteSourceRequest (stages j)) :
    actualU1CutoffSource stages j q =
      (stages j).originalExpectation q.degree q.rows := rfl

#print axioms actualU1_finite_source_literal
#print axioms actualU1_denominator_expanded
#print axioms actualU1_numerator_expanded
#print axioms actualU1_source_quotient_expanded
#print axioms actualU1_empty_word_original_vacuum
#print axioms actualU1_cutoff_source_literal
end
end XuGap
