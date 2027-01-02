import Su2Thermal.TestData

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/Normalization.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure
variable (r : FixedRegulator) (m : ℝ)

theorem denominator_ne (hm : 0 < m) :
    denominator (n := r.geometry.n) r.beta m ≠ 0 := by
  rw [← massZ_cast r m]
  exact Complex.ofReal_ne_zero.mpr (massZ_pos r m hm).ne'

theorem density_continuous {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    Continuous (fun U => (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U)) := by
  obtain ⟨F,hF,h⟩ := hf
  refine (actual_weighted_word_continuous r.beta m k F hF
    (actual_slack_admitted r.beta)).congr ?_
  intro U
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha]
  · rw [h U ha]

theorem coefficient_integrable {k : ℕ} {f : r.gaugeConfig → Fin k → r.slots → ℂ}
    (hf : Covered r f) :
    Integrable (fun U => (gaugeDensity r.beta U : ℂ) * fieldWord U m k (f U))
      (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  exact (density_continuous r m hf).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/GramInterval.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
variable (r : FixedRegulator) (U : r.gaugeConfig) (m μ : ℝ)
  (ha : gaugeDensity r.beta U ≠ 0)
include ha

theorem high_inverse (hm : 1 ≤ m) : ‖(kernel U m)⁻¹‖ ≤ 1 := by
  have hu := kernel_unit r.beta U m r.geometry.even ha (by linarith)
  have hq : star (-WardGram.second U) * (-WardGram.second U) = 1 := by
    rw [star_neg,neg_mul_neg,second_unit r.beta U ha]
  have h := two_lower _ _ (kernel U m)⁻¹ (first_unit _) hq
    (a := (1+m)/2) (b := (m-1)/2) (by linarith) (by linarith)
  rw [smul_neg,← neg_smul,← Complex.ofReal_neg,show -((m-1)/2) = (1-m)/2 by ring,
    ← pencil,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu),
    norm_one,show (1+m)/2 - (m-1)/2 = 1 by ring,one_mul] at h
  exact h

theorem interval_inverse (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m) :
    ‖(kernel U m)⁻¹‖ ≤ μ⁻¹ := by
  rcases le_total m 1 with h|h
  · exact (inverse_bound r.beta U m r.geometry.even ha (hp.trans_le hm) h).trans (inv_anti₀ hp hm)
  exact (high_inverse r U m ha h).trans (one_le_inv₀ hp |>.mpr ht)

theorem interval_word (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    {k : ℕ} (f : Fin k → r.slots → ℂ) :
    ‖fieldWord U m k f‖ ≤ ‖vacuum U m‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)) := by
  have h := solved_uniform (kernel U m) (orderRows f) (slot_even _)
    (skew_majorana r.beta U m ha) (kernel_unit r.beta U m r.geometry.even ha (hp.trans_le hm))
    (interval_inverse r U m μ ha hp ht hm)
  simp only [orderRows,len_order] at h
  exact h

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/GramIntegral.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
variable (r : FixedRegulator) (m μ : ℝ)

theorem integrate_mass (hm : 0 < m) {C : ℝ} (hC : 0 ≤ C) (S : Set r.gaugeConfig)
    (F : r.gaugeConfig → ℂ) (h : ∀ U, ‖F U‖ ≤ massWeight r m U * C) :
    (∫ U in S, ‖F U / denominator (n := r.geometry.n) r.beta m‖ ∂linkMeasure r.geometry.n) ≤ C ∧
    ‖∫ U in S, F U / denominator (n := r.geometry.n) r.beta m ∂linkMeasure r.geometry.n‖ ≤ C := by
  have hz := massZ_pos r m hm
  have hi := ((mass_integrable r m).mul_const C).div_const (massZ r m)
  have hb : (∫ U in S, ‖F U / denominator (n := r.geometry.n) r.beta m‖
      ∂linkMeasure r.geometry.n) ≤ C := by
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      hi.restrict (Eventually.of_forall fun U => ?_)).trans ?_
    · dsimp only
      rw [norm_div,← massZ_cast,Complex.norm_of_nonneg hz.le]
      exact div_le_div_of_nonneg_right (h U) hz.le
    · refine (setIntegral_le_integral hi (Eventually.of_forall fun U =>
        div_nonneg (mul_nonneg (nonnegative_mass_weight r m hm U) hC) hz.le)).trans_eq ?_
      rw [integral_div,integral_mul_const,← massZ_eq,mul_div_cancel_left₀ _ hz.ne']
  exact ⟨hb,(norm_integral_le_integral_norm _).trans hb⟩

theorem gram_dominate (hp : 0 < μ) (ht : μ ≤ 1) (hm : μ ≤ m)
    (U : r.gaugeConfig) {k : ℕ} (f : Fin k → r.slots → ℂ) (c : ℂ)
    {C : ℝ} (h : gaugeDensity r.beta U ≠ 0 → ‖c‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)) ≤ C) :
    ‖c * ((gaugeDensity r.beta U : ℂ) * fieldWord U m k f)‖ ≤ massWeight r m U * C := by
  by_cases ha : gaugeDensity r.beta U = 0
  · simp [ha,massWeight]
  have he : massWeight r m U = ‖(gaugeDensity r.beta U : ℂ)‖ * ‖vacuum U m‖ := by
    rw [← norm_mul,← mass_cast,Complex.norm_of_nonneg (nonnegative_mass_weight r m (hp.trans_le hm) U)]
  rw [norm_mul,norm_mul]
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (interval_word r U m μ ha hp ht hm f) (norm_nonneg _))
      (norm_nonneg _)) ?_
  rw [he]
  exact le_trans (le_of_eq (by ring : ‖c‖ * (‖(gaugeDensity r.beta U : ℂ)‖ *
    (‖vacuum U m‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)))) =
    ‖(gaugeDensity r.beta U : ℂ)‖ * ‖vacuum U m‖ *
      (‖c‖ * ∏ j, (Real.sqrt μ⁻¹ * len (f j)))))
    (mul_le_mul_of_nonneg_left (h ha) (by positivity))

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/Gauge.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure
open SeaRoots
variable (r : FixedRegulator) (m : ℝ) (g : Frames r.geometry.n) {k : ℕ}

theorem gauge_word (U : r.gaugeConfig) (ha : gaugeDensity r.beta U ≠ 0)
    (f : Fin k → r.slots → ℂ) :
    fieldWord (SeaRoots.gauge g U) m k (fun j => f j ᵥ* star (frame g)) =
      fieldWord U m k f := by
  have h := source_congruence (majoranaMatrix U m) (star (frame g))
    (skew_majorana r.beta U m ha) f
  rw [frame_transpose, ← order_det, ordered_orientation r.geometry, mul_one] at h
  change orderedWord _ _ (orderedMatrix (turn g (majoranaMatrix U m))) _ = _ at h
  rw [turn_majorana] at h
  exact h

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/Tail.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure
open ActualU1PolarityConvergenceU01 ActualU1PolaritySpectralU01
variable {n : Shape}

theorem grading_norm : ‖chir (n := n)‖ = 1 :=
  ActualU1MatrixSpectralU01.unitary_norm _ (by rw [chir_star,chir_sq])

theorem scalar_tail (H : Op n) (h : ‖slack H‖ ≤ 1023/1024) (L : ℕ) :
    ‖(∑' j : ℕ, (signCoeff j : ℂ) • (slack H)^j) -
      ∑ j ∈ Finset.range L, (signCoeff j : ℂ) • (slack H)^j‖ ≤
      1024 * (1023/1024:ℝ)^L := by
  let w := fun j : ℕ => (signCoeff j : ℂ) • (slack H)^j
  let q : ℝ := 1023/1024
  have hq : 0 ≤ q := by norm_num [q]
  have h₁ : q < 1 := by norm_num [q]
  have hw (j : ℕ) : ‖w j‖ ≤ q^j := by
    unfold w
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (signCoeff_nonneg j)]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (signCoeff_le_one j)).trans
      (norm_pow_le _ _)).trans (pow_le_pow_left₀ (norm_nonneg _) h _)
  have hqsum := summable_geometric_of_lt_one hq h₁
  have hs : Summable w := Summable.of_norm_bounded _ hqsum hw
  have ht (j : ℕ) : ‖w (j+L)‖ ≤ q^j*q^L := by rw [← pow_add]; exact hw _
  have hnorm := Summable.of_nonneg_of_le (fun j => norm_nonneg (w (j+L))) ht (hqsum.mul_right (q^L))
  change ‖(∑' j, w j) - ∑ j ∈ Finset.range L, w j‖ ≤ 1024 * q^L
  rw [← hs.sum_add_tsum_nat_add L,add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hnorm).trans
    ((hnorm.tsum_le_tsum ht (hqsum.mul_right (q^L))).trans ?_)
  rw [tsum_mul_right,tsum_geometric_of_lt_one hq h₁]
  norm_num [q]

theorem overlap_tail (β : ℝ) (U : Config n) (h : gaugeDensity β U ≠ 0) (L : ℕ) :
    ‖overlap U - partialOverlap L U‖ ≤ 256 * (1023/1024:ℝ)^L := by
  have ht := scalar_tail _ (actual_slack_admitted β U h) L
  have hH : ‖(1/16:ℂ) • wilsonH U‖ ≤ (1/2:ℝ) := by
    have hm := actual_wilson_norm_bound β U h
    have hn : ‖wilsonH U‖ ≤ 8 := by nlinarith
    rw [norm_smul]
    norm_num
    linarith
  unfold overlap polarity partialOverlap
  rw [← smul_sub,add_sub_add_left_eq_sub,← mul_sub,← mul_sub,norm_smul]
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)).trans ?_
  rw [grading_norm,one_mul]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hH ht (norm_nonneg _) (by norm_num))) (norm_nonneg _)).trans ?_
  norm_num
  linarith

end Thermal.Su2Construction
end
end
