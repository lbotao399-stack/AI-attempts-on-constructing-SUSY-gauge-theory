import HsqMean

/-!
# Simultaneous concentration on a finite table of complex moments
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
open LatticeGap LatticeDag LatticeDag.FieldNodes LatticeDag.Sectors ReconstructedSectors Module
namespace SectorMoments

variable {X ι : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] [Fintype ι]

theorem finite_table (z : ℕ → ι → X → ℂ) (c : ℕ → ι → ℂ)
    (i : ∀ j n, Integrable (fun x => ‖z n j x - c n j‖ ^ 2) μ)
    (l : ∀ j, Tendsto (fun n => ∫ x, ‖z n j x - c n j‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ ∀ᵐ x ∂μ, ∀ j, Tendsto
      (fun k => z (q k) j x - c (q k) j) atTop (𝓝 0) := by
  let f := fun n x => ∑ j, ‖z n j x - c n j‖ ^ 2
  have p (n x) : 0 ≤ f n x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have a (n) : Integrable (f n) μ := integrable_finset_sum _ (fun j _ => i j n)
  have t : Tendsto (fun n => ∫ x, f n x ∂μ) atTop (𝓝 0) := by
    have g := tendsto_finset_sum (Finset.univ : Finset ι) (fun j _ => l j)
    simp only [Finset.sum_const_zero] at g
    exact g.congr (fun n => (integral_finset_sum _ (fun j _ => i j n)).symm)
  obtain ⟨q,hq,r⟩ := subsequence f a p t
  refine ⟨q,hq,?_⟩
  filter_upwards [r] with x hx
  intro j
  have m : Tendsto (fun k => ‖z (q k) j x - c (q k) j‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _)
      (fun k => Finset.single_le_sum (f := fun a => ‖z (q k) a x - c (q k) a‖ ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j)) hx
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.sqrt_zero,Real.sqrt_sq (norm_nonneg _)] using m.sqrt

#print axioms SectorMoments.finite_table
end SectorMoments
