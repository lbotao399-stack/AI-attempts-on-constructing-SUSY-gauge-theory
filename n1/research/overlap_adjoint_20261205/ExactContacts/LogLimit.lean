import ExactContacts.OneLoss

/-!
# Removing the truncation in the original measure by Fatou's lemma
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

attribute [local instance] Radial.linkProb
variable {r A : ℝ} {F : Config n → ℂ} {W : Config n → ℝ}

omit [NeZero n] in
theorem limit_loss (a : Continuous F) (w : Continuous W) (y : ∀ U, 0 ≤ W U) (p : 0 ≤ A)
    (h : ∀ η : ℝ, 0 < η →
      (∫ U, shortfall r η (F U) * W U ∂linkMeasure n) ≤ A) :
    Integrable (fun U => shortfall r 0 (F U) * W U) (linkMeasure n) ∧
    (∫ U, shortfall r 0 (F U) * W U ∂linkMeasure n) ≤ A := by
  let G := fun (k : ℕ) (U : Config n) => shortfall r (1/(k+1:ℝ)) (F U) * W U
  let f := fun U => shortfall r 0 (F U) * W U
  have u (k : ℕ) : Continuous (G k) := ((shortfall_cont _ (by positivity)).comp a).mul w
  have t : 0 ≤ᶠ[ae (linkMeasure n)] f :=
    .of_forall fun U => mul_nonneg (shortfall_nonneg _ _ _) (y U)
  have j : (∫⁻ U, ENNReal.ofReal (f U) ∂linkMeasure n) ≤ ENNReal.ofReal A := by
    have m (k : ℕ) := (u k).measurable.ennreal_ofReal
    refine le_trans (lintegral_mono ?_) ((lintegral_liminf_le m).trans ?_)
    · intro U
      refine le_liminf_of_le (h:=?_)
      by_cases e : F U = 0
      · refine .of_forall fun k => ENNReal.ofReal_le_ofReal ?_
        have q : f U = 0 := by simp [f,e,shortfall]
        rw [q]
        exact mul_nonneg (shortfall_nonneg _ _ _) (y U)
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const
        (norm_pos_iff.mpr e)] with k v
      exact le_of_eq (by simp only [f,G,shortfall,max_eq_right v,max_eq_right (norm_nonneg _)])
    refine liminf_le_of_frequently_le ?_
    apply Eventually.frequently
    refine .of_forall fun k => ?_
    have i := (u k).integrable_of_hasCompactSupport (μ:=linkMeasure n) (HasCompactSupport.of_compactSpace _)
    rw [←ofReal_integral_eq_lintegral_ofReal i (.of_forall fun U =>
      mul_nonneg (shortfall_nonneg _ _ _) (y U))]
    exact ENNReal.ofReal_le_ofReal (h _ (by positivity))
  have i : Integrable f (linkMeasure n) := by
    refine ⟨Measurable.aestronglyMeasurable ?_,(hasFiniteIntegral_iff_ofReal t).mpr
      (j.trans_lt ENNReal.ofReal_lt_top)⟩
    exact ((measurable_const.max (measurable_const.div
      (measurable_const.max a.norm.measurable))).log).mul w.measurable
  exact ⟨i,(ENNReal.ofReal_le_ofReal_iff p).mp
    ((ofReal_integral_eq_lintegral_ofReal i t).trans_le j)⟩

end ExactContacts.Fluctuation
