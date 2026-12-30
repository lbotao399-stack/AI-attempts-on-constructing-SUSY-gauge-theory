import LiUniform

/-!
# Essential bounds agree with the pointwise maximum of the continuous representative
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap ENNReal
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSpectrum CyclicSpectrum
namespace SectorLInfinity
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

omit [TopologicalSpace X] in
theorem lp_bound (u : Lp ℂ ∞ μ) : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖u‖ := by
  have k : eLpNormEssSup (u : X → ℂ) μ ≠ ∞ := (Lp.memLp u).2.ne
  filter_upwards [ae_le_eLpNormEssSup (μ := μ) (f := (u : X → ℂ))] with x h
  rw [Lp.norm_def,eLpNorm_exponent_top]
  rw [← ofReal_norm] at h
  exact (ENNReal.toReal_ofReal (norm_nonneg _)).symm.trans_le (ENNReal.toReal_mono k h)

omit [TopologicalSpace X] in
theorem le_lp_bound (u : Lp ℂ ∞ μ) {c : ℝ} (k : 0 ≤ c)
    (h : ∀ᵐ x ∂μ, ‖u x‖ ≤ c) : ‖u‖ ≤ c := by
  rw [Lp.norm_def,eLpNorm_exponent_top]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (eLpNormEssSup_le_of_ae_bound h)).trans_eq (ENNReal.toReal_ofReal k)

theorem norm_coord [CompactSpace X] (p : FullSupport μ) {F : C(X,ℂ)}
    {u : Lp ℂ ∞ μ} (j : (F : X → ℂ) =ᵐ[μ] u) : ‖F‖ = ‖u‖ := by
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    apply everywhere p (isClosed_le F.continuous.norm continuous_const)
    filter_upwards [j,lp_bound u] with x e h
    rwa [e]
  · apply le_lp_bound u (norm_nonneg _)
    filter_upwards [j] with x e
    rw [← e]
    exact F.norm_coe_le_norm x

theorem bounded [CompactSpace X] [BorelSpace X] (F : C(X,ℂ)) :
    MemLp (F : X → ℂ) ∞ μ :=
  memLp_top_of_bound F.continuous.aestronglyMeasurable ‖F‖
    (.of_forall (F.norm_coe_le_norm))

#print axioms SectorLInfinity.lp_bound
#print axioms SectorLInfinity.le_lp_bound
#print axioms SectorLInfinity.norm_coord
#print axioms SectorLInfinity.bounded
end SectorLInfinity
