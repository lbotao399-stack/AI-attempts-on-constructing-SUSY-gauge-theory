import XuGap.ActualCompactL2Approx
noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
open CompactlySupported CompactlySupportedContinuousMap
namespace XuGap

theorem boundedSymbol_approx_all_dominated (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (ν : Measure FourMomentum) [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(FourMomentum,ℂ), ∀ μ : Measure FourMomentum, μ ≤ ν →
      (∫ p, ‖f p-g p‖^2 ∂μ) ≤ ε := by
  obtain ⟨g,hg⟩ := boundedSymbol_approx_compactL2 f hf ν hε
  refine ⟨g,fun μ hμ => ?_⟩
  have hgs : BoundedSymbol (fun p => g p) := by
    have hc : Continuous (fun p => g p) := map_continuous g
    obtain ⟨C,hC⟩ := g.hasCompactSupport.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨hc.measurable,max C 0,fun p => ?_⟩
    by_cases h : p ∈ tsupport g
    · exact (hC p h).trans (le_max_left _ _)
    · have h0 : g p = 0 := by by_contra hn; exact h (subset_closure hn)
      change ‖g p‖ ≤ max C 0
      rw [h0,norm_zero]
      exact le_max_right _ _
  obtain ⟨hmf,Cf,hCf⟩ := hf
  obtain ⟨hmg,Cg,hCg⟩ := hgs
  have hm : Measurable (fun p => f p-g p) := hmf.sub hmg
  let C := Cf+Cg
  have hC (p : FourMomentum) : ‖f p-g p‖ ≤ C := (norm_sub_le _ _).trans (add_le_add (hCf p) (hCg p))
  have hmem : MemLp (fun p => f p-g p) 2 ν :=
    MemLp.of_bound hm.aestronglyMeasurable C (Eventually.of_forall hC)
  have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hmem
  exact (integral_mono_measure hμ (Eventually.of_forall fun _ => sq_nonneg _) hi).trans hg

#print axioms XuGap.boundedSymbol_approx_all_dominated
end XuGap
