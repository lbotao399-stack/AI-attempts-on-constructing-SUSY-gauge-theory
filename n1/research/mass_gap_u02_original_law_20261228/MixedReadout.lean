import XuGap.MixedProducts

/-!
# Signed and absolute reconstruction on one finite law

The same argument sums the unnormalized absolute mass. Large values of
a restricted Pfaffian minor cannot be ruled out by a small vacuum mass.
-/

noncomputable section
open Matrix MeasureTheory
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {k : ℕ} {r : ActualU1FiniteRegulator}

theorem integral_original_sectors {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : r.gaugeConfig → E} (hf : Integrable f (linkMeasure r.geometry.n))
    (hk : Function.support f ⊆ activeBelow r k) :
    (∑ j ∈ Finset.range (k+1), ∫ U in originalSector r j, f U ∂linkMeasure r.geometry.n) =
      ∫ U, f U ∂linkMeasure r.geometry.n := by
  simp_rw [← integral_indicator (originalSector_measurable r _)]
  rw [← integral_finset_sum _ (fun j _ => hf.indicator (originalSector_measurable r j))]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro U
  dsimp only
  by_cases hz : f U = 0
  · rw [hz]
    apply Finset.sum_eq_zero
    intro j _
    by_cases hj : U ∈ originalSector r j
    · exact (Set.indicator_of_mem hj _).trans hz
    exact Set.indicator_of_not_mem hj _
  have ht := hk (show U ∈ Function.support f from hz)
  rw [Finset.sum_eq_single_of_mem (actualU1Nullity r U)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2)),Set.indicator_of_mem
      (show U ∈ originalSector r (actualU1Nullity r U) from ⟨ht.1,rfl⟩)]
  intro j _ hj
  exact Set.indicator_of_not_mem (fun h => hj h.2.symm) _

variable (F : FlagRule r.gaugeConfig) (d : ℕ)
    {B : r.gaugeConfig → Matrix (Fin k) r.slots ℂ} {s : r.gaugeConfig → ℂ}

theorem originalWeighted_support :
    Function.support (originalWeighted r s B) ⊆ activeBelow r k := by
  intro U h
  exact originalProduct_support r (B U) (show U ∈ Function.support
    (fun V => originalProduct r V (B U)) from right_ne_zero_of_mul h)

theorem mixedRead_total (hs : onOriginal r s) (hB : onOriginal r B) :
    (∑ j ∈ Finset.range (k+1), ∑ b : Fin d → Bool, mixedRead r F b (originalSector r j) s B) =
      (∫ U, originalWeighted r s B U ∂linkMeasure r.geometry.n) /
        actualU1VacuumDenominator r := by
  haveI : IsFiniteMeasure (linkMeasure r.geometry.n) := by unfold linkMeasure; infer_instance
  have hi := originalWeighted_integrable (linkMeasure r.geometry.n) hs hB
  simp only [mixedRead,← Finset.sum_div]
  rw [← integral_original_sectors hi originalWeighted_support]
  apply congrArg (fun z => z / actualU1VacuumDenominator r)
  exact Finset.sum_congr rfl fun _ _ => flagWeight_integral F d
    (hi.mono_measure Measure.restrict_le_self)

theorem mixedRead_absolute (hs : onOriginal r s) (hB : onOriginal r B) :
    (∑ j ∈ Finset.range (k+1), ∑ b : Fin d → Bool, ∫ U in originalSector r j,
      ‖flagWeight F d b U • originalWeighted r s B U‖ ∂linkMeasure r.geometry.n) =
      ∫ U, ‖originalWeighted r s B U‖ ∂linkMeasure r.geometry.n := by
  haveI : IsFiniteMeasure (linkMeasure r.geometry.n) := by unfold linkMeasure; infer_instance
  have hi := originalWeighted_integrable (linkMeasure r.geometry.n) hs hB
  have hm : Function.support (fun U => ‖originalWeighted r s B U‖) ⊆ activeBelow r k := by
    intro U h
    exact originalWeighted_support (show U ∈ Function.support (originalWeighted r s B)
      from norm_ne_zero_iff.mp h)
  rw [← integral_original_sectors hi.norm hm]
  exact Finset.sum_congr rfl fun _ _ => flagWeight_mass F d
    (hi.mono_measure Measure.restrict_le_self)

end XuGap

#print axioms XuGap.integral_original_sectors
#print axioms XuGap.originalWeighted_support
#print axioms XuGap.mixedRead_total
#print axioms XuGap.mixedRead_absolute
