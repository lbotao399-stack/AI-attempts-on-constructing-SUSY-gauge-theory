import HspClaim

/-!
# A real second-moment bound from approximating nonnegative observables
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

theorem second_bound {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f g : X → ℝ} (a : ℕ → X → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (mf : AEStronglyMeasurable f μ) (hf : 0 ≤ᵐ[μ] f) (h : f ≤ᵐ[μ] g)
    (i : ∀ n, Integrable (a n) μ) (j : ∀ n, 0 ≤ᵐ[μ] a n)
    (l : ∀ᵐ x ∂μ, Tendsto (fun n => a n x) atTop (𝓝 (g x)))
    (s : Tendsto (fun n => ∫ x, a n x ∂μ) atTop (𝓝 b)) :
    Integrable f μ ∧ (∫ x, f x ∂μ) ≤ b := by
  let u := fun n x => ENNReal.ofReal (a n x)
  have e : Tendsto (fun n => ∫⁻ x, u n x ∂μ) atTop (𝓝 (ENNReal.ofReal b)) := by
    refine (ENNReal.tendsto_ofReal s).congr fun n => ?_
    exact ofReal_integral_eq_lintegral_ofReal (i n) (j n)
  have r : (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≤ ENNReal.ofReal b := by
    refine le_trans ?_ ((lintegral_liminf_le' (f := u)
      (fun n => (i n).aemeasurable.ennreal_ofReal)).trans e.liminf_eq.le)
    refine lintegral_mono_ae ?_
    filter_upwards [h,l] with x hx lx
    exact (ENNReal.ofReal_le_ofReal hx).trans (ENNReal.tendsto_ofReal lx).liminf_eq.ge
  have d : Integrable f μ :=
    ⟨mf,(hasFiniteIntegral_iff_ofReal hf).mpr (r.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal d hf] at r
  exact ⟨d,(ENNReal.ofReal_le_ofReal_iff hb).mp r⟩

#print axioms SectorMoments.second_bound
end SectorMoments
