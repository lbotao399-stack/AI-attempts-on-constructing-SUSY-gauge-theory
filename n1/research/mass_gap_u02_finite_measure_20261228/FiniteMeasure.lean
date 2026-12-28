import XuGap.WeightedFlags
import XuGap.CellSupport
import XuGap.IntegratedEquation
import XuGap.PartitionIndex
import XuGap.AxialIntegral

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Simultaneous finite-stage conclusions on the literal U01 input

The quantifiers keep one regulator, Haar product and original vacuum.
No change of law on a zero-mode sector is built into this proposition.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

structure OriginalFiniteLaws : Prop where
  real_weight : ∀ U, (weight r U : ℂ) =
    (gaugeDensity r.beta U : ℂ) * vacuum U masslessTuning
  nonnegative : ∀ U, 0 ≤ weight r U
  positive : 0 < (XuGap.actualU1VacuumDenominator r).re
  probability : IsProbabilityMeasure (law r)
  normalized : XuGap.actualU1SourceFunctional r (emptyRequest r) = 1
  gauge_test : ∀ c, tested r (emptyRequest r) c Set.univ = ∫ U, c U ∂law r
  vacuum_sector : ∀ᵐ U ∂law r, U ∈ indexSector r 0 0
  physical : ∀ q, PhysicalList r q → InDomain r q
  regularity : ∀ q, InDomain r q → Integrable (sourceDensity r q) (linkMeasure r.geometry.n)
  original : ∀ q, tested r q (fun _ => 1) Set.univ = XuGap.actualU1SourceFunctional r q
  saturation : ∀ (q : XuGap.ActualU1FiniteSourceRequest r) U, U ∈ modeSector r q.degree →
    (sourceDensity r q U ≠ 0 ↔ seesModes r U (q.rows U))
  flags : ∀ q c, InDomain r q → Covered r c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Set r.gaugeConfig),
      (∀ i, MeasurableSet (f i)) →
      tested r q c Set.univ =
        ∑ k ∈ range (slotCount r.geometry.n + 1),
          ∑ j ∈ Icc (-(k:ℤ)) k,
            ∑ p : ι → Bool, tested r q c (indexSector r k j ∩ patternSet r f p)
  equation : ∀ q c S u g, InDomain r q → Covered r c → Covered r u → Covered r g →
    tested r (insertEquation r q u g) c S =
      tested r q (paired r c u g) S -
        ∑ j, tested r (replaceSource r q u j) (paired r c (fun U => q.rows U j) g) S
  isolated : ∀ (g : SourceRow r) c S (q : XuGap.ActualU1FiniteSourceRequest r) (i : Fin q.degree),
    (∀ U, q.rows U i = r.physicalEquationRow U (g U)) →
    (∀ U, gaugeDensity r.beta U ≠ 0 → ∀ j, j ≠ i → Apart r (g U) (q.rows U j)) →
    tested r q c S = 0
  cell : ∀ (i j : r.slots),
    XuGap.actualU1SourceFunctional r (insertEquation r (emptyRequest r)
      (fun _ => r.physicalFieldRow (Pi.single j 1)) (fun _ => Pi.single i 1)) =
      (r.spacing:ℂ)^4 *
        (if i.1 = j.1 ∧ i.2.2 = j.2.2 then -chargeSpin i.2.1 j.2.1 else 0)

theorem finite_laws : OriginalFiniteLaws r where
  real_weight := weight_cast r
  nonnegative := weight_nonneg r
  positive := actual_partition_pos r
  probability := vacuum_probability r
  normalized := actual_normalized r
  gauge_test := tested_empty r
  vacuum_sector := vacuum_origin r
  physical := fun _ h => physical_domain r h
  regularity := covered_integrable r
  original := tested_univ r
  saturation := exact_sector r
  flags := fun q c hq hc => tested_flags r q c hq hc
  equation := mixed_equation r
  isolated := fun g c S _ => isolated_all_degrees r g c S
  cell := cell_contact r

theorem every_finite_stage (stages : XuGap.ActualU1FiniteStages) (j : ℕ) :
    OriginalFiniteLaws (stages j) ∧
      ∀ q, XuGap.actualU1CutoffSource stages j q = tested (stages j) q (fun _ => 1) Set.univ :=
  ⟨finite_laws _,fun q => (tested_univ (stages j) q).symm⟩

#print axioms XuGap.OriginalMeasure.finite_laws
#print axioms XuGap.OriginalMeasure.every_finite_stage

end XuGap.OriginalMeasure
