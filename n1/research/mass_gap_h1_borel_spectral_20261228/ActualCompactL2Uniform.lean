import XuGap.ActualCompactL2Dominated
import XuGap.ActualCompactClip

noncomputable section
open MeasureTheory Filter Topology Set
open scoped ENNReal
open CompactlySupported CompactlySupportedContinuousMap
namespace XuGap

theorem boundedSymbol_uniformApprox_all_dominated (f : FourMomentum → ℂ) (hf : BoundedSymbol f)
    (K : ℝ) (hK : 0 < K) (hk : ∀ p, ‖f p‖ ≤ K)
    (ν : Measure FourMomentum) [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε) :
    ∃ g : C_c(FourMomentum,ℂ), (∀ p, ‖g p‖ ≤ K) ∧ ∀ μ : Measure FourMomentum, μ ≤ ν →
      (∫ p, ‖f p-g p‖^2 ∂μ) ≤ ε := by
  obtain ⟨g,hg⟩ := boundedSymbol_approx_all_dominated f hf ν (show 0 < ε/4 by positivity)
  refine ⟨compactClip K hK g,fun p => actualClip_bound K hK (g p),fun μ hμ => ?_⟩
  letI : IsFiniteMeasure μ := ⟨(hμ univ).trans_lt (measure_lt_top ν univ)⟩
  have hbounded (g : C_c(FourMomentum,ℂ)) : BoundedSymbol (fun p => g p) := by
    have hc : Continuous (fun p => g p) := map_continuous g
    obtain ⟨C,hC⟩ := g.hasCompactSupport.exists_bound_of_continuousOn hc.continuousOn
    refine ⟨hc.measurable,max C 0,fun p => ?_⟩
    by_cases h : p ∈ tsupport g
    · exact (hC p h).trans (le_max_left _ _)
    · have h0 : g p = 0 := by by_contra hn; exact h (subset_closure hn)
      change ‖g p‖ ≤ max C 0
      rw [h0,norm_zero]
      exact le_max_right _ _
  have hinteg (g : C_c(FourMomentum,ℂ)) : Integrable (fun p => ‖f p-g p‖^2) μ := by
    obtain ⟨hmf,Cf,hCf⟩ := hf
    obtain ⟨hmg,Cg,hCg⟩ := hbounded g
    have hm : Measurable (fun p => f p-g p) := hmf.sub hmg
    have hC (p : FourMomentum) : ‖f p-g p‖ ≤ Cf+Cg :=
      (norm_sub_le _ _).trans (add_le_add (hCf p) (hCg p))
    have hmem : MemLp (fun p => f p-g p) 2 μ :=
      MemLp.of_bound hm.aestronglyMeasurable _ (Eventually.of_forall hC)
    exact (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hmem
  calc
    _ ≤ ∫ p, 4*‖f p-g p‖^2 ∂μ := by
      apply integral_mono (hinteg _) ((hinteg g).const_mul 4)
      intro p
      change ‖f p-actualClip K (g p)‖^2 ≤ 4*‖f p-g p‖^2
      have h := actualClip_error K hK (g p) (f p) (hk p)
      rw [norm_sub_rev (actualClip K (g p)) (f p),norm_sub_rev (g p) (f p)] at h
      nlinarith [mul_self_le_mul_self (norm_nonneg _) h]
    _ = 4*(∫ p, ‖f p-g p‖^2 ∂μ) := integral_const_mul _ _
    _ ≤ ε := by linarith [hg μ hμ]
#print axioms XuGap.boundedSymbol_uniformApprox_all_dominated
end XuGap
