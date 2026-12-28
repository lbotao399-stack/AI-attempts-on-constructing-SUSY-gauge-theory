import XuGap.ModeSaturation
import XuGap.VacuumSupport

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Measurable zero-mode strata derived from the full source polynomial
-/

open MeasureTheory XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
variable (r : XuGap.ActualU1FiniteRegulator)

def active (k : ℕ) : Set r.gaugeConfig :=
  {U | gaugeDensity r.beta U ≠ 0 ∧
    ∃ f : Fin k → r.slots → ℂ, fieldWord U masslessTuning k f ≠ 0}

def modeSector (k : ℕ) : Set r.gaugeConfig :=
  {U | gaugeDensity r.beta U ≠ 0 ∧ modeCount r U = k}

theorem active_open (k : ℕ) : IsOpen (active r k) := by
  rw [isOpen_iff_forall_mem_open]
  rintro U ⟨hU,f,hf⟩
  let F := fun V : r.gaugeConfig =>
    (gaugeDensity r.beta V:ℂ) * fieldWord V masslessTuning k f
  have hc : Continuous F := actual_weighted_word_continuous _ _ _ (fun _ => f) continuous_const
    (fun V h => actual_slack_admitted r.beta V h)
  refine ⟨{V | F V ≠ 0},?_,isOpen_ne_fun hc continuous_const,
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hU) hf⟩
  intro V hV
  obtain ⟨d,h⟩ := mul_ne_zero_iff.mp (show F V ≠ 0 from hV)
  exact ⟨Complex.ofReal_ne_zero.mp d,f,h⟩

theorem sector_exact (k : ℕ) :
    modeSector r k = active r k \ ⋃ j < k, active r j := by
  ext U
  constructor
  · rintro ⟨ha,hk⟩
    subst k
    refine ⟨⟨ha,first_physical_source r U ha⟩,?_⟩
    intro h
    obtain ⟨j,hj,_,f,hf⟩ := Set.mem_iUnion₂.mp h
    exact (not_lt_of_ge (necessary_modes r U ha f hf).1) hj
  · rintro ⟨⟨ha,f,hf⟩,hm⟩
    refine ⟨ha,le_antisymm (necessary_modes r U ha f hf).1 ?_⟩
    apply le_of_not_gt
    intro hlt
    exact hm (Set.mem_iUnion₂.mpr ⟨modeCount r U,hlt,ha,first_physical_source r U ha⟩)

theorem sector_measurable (k : ℕ) : MeasurableSet (modeSector r k) := by
  rw [sector_exact]
  exact (active_open r k).measurableSet.diff
    (isOpen_iUnion (fun j => isOpen_iUnion (fun _ => active_open r j))).measurableSet

theorem sector_disjoint {j k : ℕ} (hne : j ≠ k) :
    Disjoint (modeSector r j) (modeSector r k) := by
  apply Set.disjoint_left.mpr
  exact fun _ x y => hne (x.2.symm.trans y.2)

theorem sector_even {k : ℕ} {U : r.gaugeConfig} (h : U ∈ modeSector r k) :
    Even k ∧ k ≤ slotCount r.geometry.n := by
  rw [← h.2]
  exact (physical_leading r U h.1).2.2

theorem regular_sector (U : r.gaugeConfig) : U ∈ modeSector r 0 ↔ 0 < weight r U := by
  rw [weight_positive]
  refine and_congr_right fun ha => ?_
  rw [FixedRegulator.actualD,← vacuum_detects_unit _ _ _ r.geometry.even ha,
    ← fieldWord_empty]
  constructor
  · intro h
    have t := first_physical_source r U ha
    rw [h] at t
    obtain ⟨f,hf⟩ := t
    rwa [show f = (fun j => Fin.elim0 j) from funext fun j => Fin.elim0 j] at hf
  · intro h
    exact Nat.eq_zero_of_le_zero (necessary_modes r U ha _ h).1

theorem vacuum_sector : ∀ᵐ U ∂law r, U ∈ modeSector r 0 :=
  (regular_vacuum r).mono (fun U h =>
    (regular_sector r U).mpr ((weight_positive r U).mpr h))

#print axioms XuGap.OriginalMeasure.active_open
#print axioms XuGap.OriginalMeasure.sector_exact
#print axioms XuGap.OriginalMeasure.sector_measurable
#print axioms XuGap.OriginalMeasure.sector_disjoint
#print axioms XuGap.OriginalMeasure.sector_even
#print axioms XuGap.OriginalMeasure.regular_sector
#print axioms XuGap.OriginalMeasure.vacuum_sector

end XuGap.OriginalMeasure
