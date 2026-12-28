import XuGap.FlagIntegral
import XuGap.SectorReadout
import XuGap.VacuumContacts

/-!
# One denominator for all finite flag histories in every exact sector

The bounds here control regrouping of a fixed integrable observation.
They do not assert a small probability for any prescribed rough event.
-/

noncomputable section
open MeasureTheory Matrix
namespace XuGap

variable (r : ActualU1FiniteRegulator) (F : FlagRule r.gaugeConfig) {j : ℕ}

def originalFlagRead (q : ActualU1FiniteSourceRequest r) (k : ℕ) (b : Fin j → Bool) : ℂ :=
  (∫ U in originalSector r k, flagWeight F j b U • originalProduct r U (q.rows U)
      ∂ActualFiniteSU2OverlapU01.linkMeasure r.geometry.n) / actualU1VacuumDenominator r

theorem originalFlagRead_sum (q : ActualU1FiniteSourceRequest r) (k j : ℕ)
    (h : Integrable (fun U => originalProduct r U (q.rows U))
      (ActualFiniteSU2OverlapU01.linkMeasure r.geometry.n)) :
    (∑ b : Fin j → Bool, originalFlagRead r F q k b) = originalSectorRead r q k := by
  simp only [originalFlagRead,originalSectorRead,← Finset.sum_div]
  rw [flagWeight_integral F j (h.mono_measure Measure.restrict_le_self)]

theorem actualU1_flagged_sectors (q : ActualU1FiniteSourceRequest r) (j : ℕ)
    (h : ∀ i : Fin q.degree, ∃ f : r.gaugeConfig → r.slots → ℂ, Continuous f ∧
      ∀ U, originalActive r U → q.rows U i = f U) :
    actualU1SourceFunctional r q =
      ∑ k ∈ Finset.range (q.degree+1), ∑ b : Fin j → Bool, originalFlagRead r F q k b := by
  rw [actualU1_represented_sectors r q h]
  apply Finset.sum_congr rfl
  intro k _
  exact (originalFlagRead_sum r F q k j
    (actualU1_numerator_integrable_of_row_representatives r q h)).symm

theorem actualU1_flag_vacuum (b : Fin j → Bool) :
    originalFlagRead r F (actualU1EmptyRequest r) 0 b =
      ∫ U, (flagWeight F j b U : ℂ) ∂actualU1Law r := by
  rw [actualU1Law_integral,originalFlagRead]
  refine congrArg (fun z : ℂ => z / actualU1VacuumDenominator r) ?_
  rw [← integral_indicator (originalSector_measurable r 0)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  let B : Matrix (Fin 0) r.slots ℂ := fun i => Fin.elim0 i
  change (originalSector r 0).indicator
    (fun V => flagWeight F j b V • originalProduct r V B) U =
    (_ * _) * (flagWeight F j b U : ℂ)
  have he : originalProduct r U B =
      (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) *
        ActualFiniteSU2OverlapU01.vacuum U ActualFiniteSU2OverlapU01.masslessTuning := by
    rw [← ActualFiniteSU2OverlapU01.fieldWord_empty]
    rfl
  rw [← he]
  by_cases hs : U ∈ originalSector r 0
  · rw [Set.indicator_of_mem hs,Complex.real_smul,mul_comm]
  have hz : originalProduct r U B = 0 := by
    by_contra h
    have ht := originalProduct_support r B (show U ∈ Function.support
      (fun V => originalProduct r V B) from h)
    exact hs ⟨ht.1,Nat.eq_zero_of_le_zero ht.2⟩
  rw [Set.indicator_of_not_mem hs,hz,zero_mul]

theorem actualU1_flag_probability (j : ℕ) :
    (∑ b : Fin j → Bool, ∫ U, flagWeight F j b U ∂actualU1Law r) = 1 := by
  haveI := actualU1Law_probability r
  exact flagWeight_probability F j

end XuGap

#print axioms XuGap.originalFlagRead_sum
#print axioms XuGap.actualU1_flagged_sectors
#print axioms XuGap.actualU1_flag_vacuum
#print axioms XuGap.actualU1_flag_probability
