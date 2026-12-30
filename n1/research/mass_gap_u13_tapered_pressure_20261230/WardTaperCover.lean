import XuGap.WardTaperHaar

/-!
# Use any valid member of a fixed finite Haar net, allowing field-dependent choices
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n] {β : ℝ} {F : Type*} [Fintype F]
  {a : Slot n → ℝ} {b : F → Slot n → ℝ} {g : F → Config n} {w : F → ℝ}
  {S : Set (Config n)}

theorem translated_bound (hs : MeasurableSet S) (hw : ∀ k, 0 ≤ w k)
    (h : ∀ U ∈ S, gaugeDensity β U ≠ 0 →
      ∃ k, density β a U ≤ w k * density β (b k) (g k * U)) :
    (∫ U in S, density β a U ∂linkMeasure n) ≤ ∑ k, w k * total β (b k) := by
  let cost (k : F) (U : Config n) := w k * density β (b k) (g k * U)
  have hi (k : F) : Integrable (cost k) (linkMeasure n) :=
    (shift_int β (b k) (g k)).const_mul (w k)
  have hn (U : Config n) (k : F) : 0 ≤ cost k U := mul_nonneg (hw k) (density_nn _ _ _)
  have hc : Integrable (fun U => ∑ k, cost k U) (linkMeasure n) :=
    integrable_finset_sum _ (fun k _ => hi k)
  refine le_trans (setIntegral_mono_on (density_int β a).integrableOn hc.integrableOn hs ?_)
    ((setIntegral_le_integral hc
      (Filter.Eventually.of_forall fun U => Finset.sum_nonneg fun k _ => hn U k)).trans ?_)
  · intro U hU
    by_cases hu : gaugeDensity β U = 0
    · rw [density,hu,zero_mul]
      exact Finset.sum_nonneg fun k _ => hn U k
    obtain ⟨k,hk⟩ := h U hU hu
    exact hk.trans (Finset.single_le_sum (f := fun j => cost j U)
      (fun j _ => hn U j) (Finset.mem_univ k))
  · rw [integral_finset_sum _ (fun k _ => hi k)]
    refine Finset.sum_le_sum fun k _ => ?_
    unfold cost
    rw [integral_const_mul,shift_integral]

#print axioms XuGap.WardTaper.translated_bound

end XuGap.WardTaper
