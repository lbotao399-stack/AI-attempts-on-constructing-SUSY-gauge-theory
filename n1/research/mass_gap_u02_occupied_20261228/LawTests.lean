import XuGap.PolynomialReading

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A common expectation for the four presentations
-/

open MeasureTheory
variable {r : XuGap.ActualU1FiniteRegulator} {W : Family r}
    {q : XuGap.ActualU1FiniteSourceRequest r} {c : r.gaugeConfig → ℂ}

theorem FiniteReading.tests (w : FiniteReading r W) (h : InDomain r q) (t : Covered r c) :
    RawSum r (fun U => c U * density r W q U) := (w q h).multiply _ t

theorem FiniteReading.integrable (w : FiniteReading r W) (h : InDomain r q)
    (t : Covered r c) (S : Set r.gaugeConfig) :
    IntegrableOn (fun U => c U * density r W q U) S (linkMeasure r.geometry.n) :=
  (w.tests h t).integrable S

theorem FiniteReading.sectors (w : FiniteReading r W) (h : InDomain r q) (t : Covered r c)
    {ι : Type} [Fintype ι] [DecidableEq ι] (flags : ι → Set r.gaugeConfig)
    (hm : ∀ i, MeasurableSet (flags i)) :
    expectation r W q c Set.univ =
      ∑ k ∈ range (slotCount r.geometry.n + 1),
        ∑ j ∈ Icc (-(k:ℤ)) k,
          ∑ p : ι → Bool, expectation r W q c (indexSector r k j ∩ patternSet r flags p) :=
  (w.tests h t).flags flags hm

theorem same_test (q : XuGap.ActualU1FiniteSourceRequest r) (b : r.gaugeConfig → ℂ)
    (S : Set r.gaugeConfig) :
    expectation r (fun U => times (auxiliary r.geometry.n) (weighted r centeredField U))
      q b S = tested r q b S := by
  have e : (fun U => times (auxiliary r.geometry.n) (weighted r centeredField U)) =
      weighted r original := by
    funext U
    change scalarWeight r U • times (auxiliary r.geometry.n) (centeredField U) = _
    rw [bare_recovered]
    rfl
  rw [e,same_integral]

theorem actual_from_centered (q : XuGap.ActualU1FiniteSourceRequest r) :
    expectation r (fun U => times (auxiliary r.geometry.n) (weighted r centeredField U))
      q (fun _ => 1) Set.univ = XuGap.actualU1SourceFunctional r q := by
  rw [same_test,tested_univ]

#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.tests
#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.integrable
#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.sectors
#print axioms XuGap.OriginalMeasure.Occupied.same_test
#print axioms XuGap.OriginalMeasure.Occupied.actual_from_centered

end XuGap.OriginalMeasure.Occupied
