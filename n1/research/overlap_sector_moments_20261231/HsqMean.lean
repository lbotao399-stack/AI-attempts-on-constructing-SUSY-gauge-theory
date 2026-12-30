import HspClaim

/-!
# Extracting a common subsequence of vanishing real errors
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem subsequence [IsFiniteMeasure μ] (f : ℕ → X → ℝ)
    (i : ∀ n, Integrable (f n) μ) (p : ∀ n x, 0 ≤ f n x)
    (l : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0)) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ x ∂μ, Tendsto (fun k => f (q k) x) atTop (𝓝 0) := by
  have t : Tendsto (fun n => ∫⁻ x, ‖f n x‖ₑ ∂μ) atTop (𝓝 0) := by
    have a := ENNReal.tendsto_ofReal l
    rw [ENNReal.ofReal_zero] at a
    refine a.congr fun n => ?_
    change ENNReal.ofReal (∫ x, f n x ∂μ) = _
    rw [ofReal_integral_eq_lintegral_ofReal (i n) (Eventually.of_forall (p n))]
    refine lintegral_congr fun x => ?_
    exact (Real.enorm_of_nonneg (p n x)).symm
  have r : TendstoInMeasure μ f atTop (fun _ => (0 : ℝ)) := by
    refine tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero
      (fun n => (i n).aestronglyMeasurable) aestronglyMeasurable_const ?_
    simpa [eLpNorm_one_eq_lintegral_enorm] using t
  exact r.exists_seq_tendsto_ae

theorem small {f : ℕ → X → ℝ} (p : ∀ n x, 0 ≤ f n x)
    (b : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, (∫ x, f n x ∂μ) < ε) :
    Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,b⟩
  exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg (p n))

#print axioms SectorMoments.subsequence
#print axioms SectorMoments.small
end SectorMoments
