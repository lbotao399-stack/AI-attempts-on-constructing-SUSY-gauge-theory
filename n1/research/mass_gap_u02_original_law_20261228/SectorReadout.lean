import XuGap.OriginalSector
import XuGap.TupleLaw

/-!
# A single vacuum denominator across all singular sectors

Every pointwise identity is integrated against the original link Haar
measure. The vacuum-law null sets are used only for the vacuum statement.
-/

noncomputable section
open Matrix MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} (r : ActualU1FiniteRegulator)

theorem originalProduct_sectors (B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ)
    (U : r.gaugeConfig) :
    (∑ j ∈ Finset.range (k+1),
      (originalSector r j).indicator (fun V => originalProduct r V (B V)) U) =
        originalProduct r U (B U) := by
  by_cases h : originalProduct r U (B U) = 0
  · rw [h]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hs : U ∈ originalSector r j
    · exact (Set.indicator_of_mem hs _).trans h
    exact Set.indicator_of_not_mem hs _
  have ht := originalProduct_support r (B U) (show U ∈ Function.support
    (fun V => originalProduct r V (B U)) from h)
  rw [Finset.sum_eq_single_of_mem (actualU1Nullity r U)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2))]
  · exact Set.indicator_of_mem (show U ∈ originalSector r (actualU1Nullity r U) from ⟨ht.1,rfl⟩) _
  intro j _ hj
  exact Set.indicator_of_not_mem (fun he : U ∈ originalSector r j => hj he.2.symm) _

def originalSectorRead (q : ActualU1FiniteSourceRequest r) (j : ℕ) : ℂ :=
  (∫ U in originalSector r j, originalProduct r U (q.rows U) ∂linkMeasure r.geometry.n) /
    actualU1VacuumDenominator r

theorem actualU1_source_sectors (q : ActualU1FiniteSourceRequest r)
    (hi : Integrable (fun U => originalProduct r U (q.rows U)) (linkMeasure r.geometry.n)) :
    actualU1SourceFunctional r q =
      ∑ j ∈ Finset.range (q.degree+1), originalSectorRead r q j := by
  let F := fun U => originalProduct r U (q.rows U)
  have he : (fun U => ∑ j ∈ Finset.range (q.degree+1), (originalSector r j).indicator F U) =
      F := funext (originalProduct_sectors r q.rows)
  change (∫ U, F U ∂linkMeasure r.geometry.n) / actualU1VacuumDenominator r = _
  simp only [originalSectorRead,← Finset.sum_div]
  congr 1
  conv_lhs => rw [← he]
  rw [integral_finset_sum _ (fun j _ => hi.indicator (originalSector_measurable r j))]
  apply Finset.sum_congr rfl
  intro j _
  exact integral_indicator (originalSector_measurable r j)

theorem actualU1_represented_sectors (q : ActualU1FiniteSourceRequest r)
    (h : ∀ j : Fin q.degree, ∃ f : r.gaugeConfig → r.slots → ℂ, Continuous f ∧
      ∀ U, originalActive r U → q.rows U j = f U) :
    actualU1SourceFunctional r q =
      ∑ j ∈ Finset.range (q.degree+1), originalSectorRead r q j :=
  actualU1_source_sectors r q (actualU1_numerator_integrable_of_row_representatives r q h)

theorem originalSectorRead_odd (q : ActualU1FiniteSourceRequest r) (hk : Odd k) :
    originalSectorRead r q k = 0 := by
  simp [originalSectorRead,originalSector_odd r hk]

theorem actualU1Law_sector_zero :
    ∀ᵐ U ∂actualU1Law r, U ∈ originalSector r 0 := by
  apply (ae_withDensity_iff (actualU1Density_continuous r).measurable.ennreal_ofReal).mpr
  refine Filter.Eventually.of_forall ?_
  intro U h
  let B : Matrix (Fin 0) r.slots ℂ := fun j => Fin.elim0 j
  have hh : originalProduct r U B ≠ 0 := by
    intro hz
    change (ActualFiniteSU2OverlapU01.gaugeDensity r.beta U : ℂ) *
      fieldWord U masslessTuning 0 (fun j => Fin.elim0 j) = 0 at hz
    rw [fieldWord_empty] at hz
    have hre := congrArg Complex.re hz
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      Complex.zero_re] at hre
    exact h (by simp [actualU1Density,hre])
  have ht := originalProduct_support r B (show U ∈ Function.support
    (fun V => originalProduct r V B) from hh)
  exact ⟨ht.1,Nat.eq_zero_of_le_zero ht.2⟩

end XuGap

#print axioms XuGap.originalProduct_sectors
#print axioms XuGap.actualU1_source_sectors
#print axioms XuGap.actualU1_represented_sectors
#print axioms XuGap.originalSectorRead_odd
#print axioms XuGap.actualU1Law_sector_zero
