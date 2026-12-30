import EnergyClaim

/-!
# Positivity sets for Radon–Nikodym densities
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.Realization

def carrier (μ ρ : Measure ℝ) : Set ℝ := {x | μ.rnDeriv ρ x ≠ 0}

theorem measurable_carrier (μ ρ : Measure ℝ) : MeasurableSet (carrier μ ρ) :=
  ((Measure.measurable_rnDeriv μ ρ) (measurableSet_singleton 0)).compl

theorem carrier_null {μ ρ : Measure ℝ} [SigmaFinite μ] [SigmaFinite ρ] (a : μ ≪ ρ)
    {s : Set ℝ} (m : MeasurableSet s) : μ s = 0 ↔ ρ (s ∩ carrier μ ρ) = 0 := by
  have q : μ s = 0 ↔ ρ.restrict (carrier μ ρ) s = 0 := by
    rw [measure_zero_iff_ae_nmem,measure_zero_iff_ae_nmem]
    have e := ae_withDensity_iff_ae_restrict (μ := ρ) (p := fun x => x ∉ s)
      (Measure.measurable_rnDeriv μ ρ)
    rw [Measure.withDensity_rnDeriv_eq _ _ a] at e
    exact e
  rwa [Measure.restrict_apply m] at q

theorem piece_ac {ν μ ρ : Measure ℝ} [SigmaFinite μ] [SigmaFinite ρ]
    (a : ν ≪ ρ) (b : μ ≪ ρ) {s : Set ℝ} (e : s ⊆ carrier μ ρ) :
    ν.restrict s ≪ μ := by
  refine Measure.AbsolutelyContinuous.mk fun t mt ht => ?_
  rw [Measure.restrict_apply mt]
  exact a (measure_mono_null (inter_subset_inter_right _ e) ((carrier_null b mt).mp ht))

#print axioms GoT.Realization.carrier
#print axioms GoT.Realization.measurable_carrier
#print axioms GoT.Realization.carrier_null
#print axioms GoT.Realization.piece_ac
end GoT.Realization
