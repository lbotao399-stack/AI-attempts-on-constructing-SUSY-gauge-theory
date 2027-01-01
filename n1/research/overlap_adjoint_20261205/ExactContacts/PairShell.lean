import ExactContacts.CommonShell

/-!
# The original pair has exponentially small relative loss in the same window
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open LatticeGap LatticeGap.Xi ExactContacts.Marked ExactContacts.Radial
namespace ExactContacts.Curvature

variable {n : ℕ} [NeZero n] {β t c C : ℝ}

variable {q L : ℝ} {P : Programme} {X : Auxiliary P} {f g : GoT.Test}

theorem sector_bare (β : ℝ) (U : Config n) :
    sectorDensity β U ≤ bare true β U := by
  rw [sectorDensity,gauge_eq]
  change _ ≤ Magnetic.gaugeDensity β U
  by_cases h : Magnetic.gaugeDensity β U = 0
  · simp [h]
  exact mul_le_of_le_one_right (Recon.Flux.density_nonneg _ _) (bounded_mass (magnetic_reachable h))

theorem density_bare (t : Marked.Profiles X.d f g) (i N : ℕ) (j : 2*X.d ≤ P.tr.side i)
    (U : Config (X.size N)) :
    (density X i N f g U).re ≤ 2 * ‖folded X.d f‖ * ‖folded X.d g‖ * bare true (P.tr.β i N) U := by
  rw [unscaled_density t i N j]
  apply (Complex.re_le_norm _).trans
  exact (sample_cap (X.lattice N) _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (sector_bare _ _) (by positivity))

theorem marked_tails (h : pair_test q 2 L) (t : Marked.Profiles X.d f g) (x : f ≠ 0) (y : g ≠ 0) :
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → 1 ≤ P.tr.β i N →
      P.tr.β i N ≤ (X.size N:ℝ)^2 →
      (∫ U in outside true (X.size N) (P.tr.β i N) L,
        (density X i N f g U).re ∂linkMeasure (X.size N)) ≤
        q^((X.size N)^4) * Marked.total X i N f g := by
  filter_upwards [h t x y, ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).comp (volume_tends X)).eventually
      (eventually_ge_atTop (2 * ‖folded X.d f‖ * ‖folded X.d g‖))] with N r u
  intro i j p k
  apply le_trans _ (r i j p k true)
  rw [removed,←integral_const_mul]
  refine setIntegral_mono_ae (Marked.finite X i N f g).integrableOn
    ((bare_int _ _).const_mul _).integrableOn (.of_forall fun U => ?_)
  exact (density_bare t i N j U).trans (mul_le_mul_of_nonneg_right u (bare_nonneg _ _ _))

end ExactContacts.Curvature
