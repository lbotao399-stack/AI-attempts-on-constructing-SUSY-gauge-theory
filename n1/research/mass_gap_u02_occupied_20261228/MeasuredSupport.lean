import XuGap.IntegratedCuts

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Positive Haar measure for a necessary surviving cut

This is a support implication. Cancellation can occur within
one integral and between different terms.
-/

open MeasureTheory

variable {r : XuGap.ActualU1FiniteRegulator} {W : Family r}
    {u z : SourceRow r} {c : r.gaugeConfig → ℂ} {l : List (SourceRow r)}

def activeCut (z : SourceRow r) (l : List (SourceRow r)) (i : Fin l.length)
    (c : r.gaugeConfig → ℂ) (U : r.gaugeConfig) : Prop :=
  gaugeDensity r.beta U ≠ 0 ∧ c U ≠ 0 ∧ (z U ⬝ᵥ l.get i U) ≠ 0 ∧
    Surviving r U (atLinks (l.eraseIdx i.val) U)

theorem weighted_ne (i : Fin l.length) (U : r.gaugeConfig) :
    cutIntegrand (weighted r W) z l i c U ≠ 0 ↔
      gaugeDensity r.beta U ≠ 0 ∧ c U ≠ 0 ∧ z U ⬝ᵥ l.get i U ≠ 0 ∧
        W U (letters (atLinks (l.eraseIdx i.val) U)) ≠ 0 := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [cutIntegrand,density_letters,weighted_apply,scalarWeight,ha]
  simp only [cutIntegrand,cutFactor,density_letters,weighted_apply,mul_ne_zero_iff,
    weight_ne r ha,ha,ne_eq,not_false_eq_true,true_and]
  simp [and_assoc,ha]

theorem active_when_nonzero
    (s : ∀ U, gaugeDensity r.beta U ≠ 0 → WordSupport r U (W U))
    (i : Fin l.length) (U : r.gaugeConfig)
    (h : cutIntegrand (weighted r W) z l i c U ≠ 0) : activeCut z l i c U := by
  obtain ⟨a,b,d,t⟩ := (weighted_ne _ _).mp h
  exact ⟨a,b,d,s U a _ t⟩

theorem positive_support {α : Type} [MeasurableSpace α] (μ : Measure α) {F : α → ℂ}
    {A : Set α} (s : ∀ x, F x ≠ 0 → x ∈ A) (h : (∫ x, F x ∂μ) ≠ 0) : 0 < μ A := by
  apply pos_iff_ne_zero.mpr
  intro q
  apply h
  have t : F =ᵐ[μ] 0 := by
    rw [Filter.EventuallyEq,ae_iff]
    exact measure_mono_null (fun x a => s x a) q
  rw [integral_congr_ae t]
  exact integral_zero _ _

theorem measured_cut (w : FiniteReading r (weighted r W)) (h : OnSupport W u z)
    (s : ∀ U, gaugeDensity r.beta U ≠ 0 → WordSupport r U (W U))
    (hc : Covered r c) (hz : Covered r z) (d : ∀ f ∈ l, Covered r f)
    (S : Set r.gaugeConfig) (t : expectation r (weighted r W) (request (u::l)) c S ≠ 0) :
    ∃ i : Fin l.length,
      expectation r (weighted r W) (request (l.eraseIdx i.val)) (cutFactor z l i c) S ≠ 0 ∧
      0 < ((linkMeasure r.geometry.n).restrict S) {U | activeCut z l i c U} := by
  rw [integrate_deletions w h hc hz d S] at t
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero t
  refine ⟨i,hi,?_⟩
  exact positive_support _ (F := cutIntegrand (weighted r W) z l i c)
    (fun U => active_when_nonzero s i U) hi

#print axioms XuGap.OriginalMeasure.Occupied.weighted_ne
#print axioms XuGap.OriginalMeasure.Occupied.active_when_nonzero
#print axioms XuGap.OriginalMeasure.Occupied.positive_support
#print axioms XuGap.OriginalMeasure.Occupied.measured_cut

end XuGap.OriginalMeasure.Occupied
