import XuGap.VacuumLocalize
import XuGap.SpinTests

/-!
# Multiplication by the momentum at almost every center
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

theorem MultipletLabels.zoom_action (μ : Measure Momentum) (k : Momentum)
    (u z : WeylPair) {v : V} {C : ℝ} (hc : 0 < C)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), ‖a.zoom μ k r v‖ ≤ C) :
    Tendsto (fun r => a.zoom μ k r (F.rightHook.direction v u z) -
      (Complex.I * momentumPair k u z) • a.zoom μ k r v) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε / C / 2 := by positivity
  obtain ⟨δ,hδ,hb⟩ := Metric.continuousAt_iff.mp
    ((spinSymbol_smooth u z).continuous.continuousAt (x := k)) _ hp
  filter_upwards [h,eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hδ),
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (zero_lt_one : (0:ℝ) < 1))]
    with r hr hd h1
  rw [dist_zero_right,a.zoom_derivative,mul_smul,← smul_sub,norm_smul,Complex.norm_I,one_mul]
  have b (p : FourMomentum) (hf : ‖p.2‖ ≤ p.1) (ht : jointVector p ∈ closedBall k r) :
      ‖pairMultiplier (‖k‖+1) u z p - momentumPair k u z‖ ≤ ε / C / 2 := by
    have he : p.1 ≤ ‖k‖ + 1 := belowEnergy_ball k h1 ht
    rw [pairMultiplier_on _ _ _ _ hf he,← dist_eq_norm]
    exact (hb ((mem_closedBall.mp ht).trans_lt hd)).le
  refine (S.select_error measurableSet_closedBall (a.zoom_selected μ k r v)
    (pairMultiplier_symbol _ u z) hp.le b).trans_lt ?_
  refine (mul_le_mul_of_nonneg_left hr hp.le).trans_lt ?_
  rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hc.ne']
  linarith

theorem MultipletLabels.zoom_direction (μ : Measure Momentum) [IsLocallyFiniteMeasure μ]
    (u z : WeylPair) (v : V) :
    ∀ᵐ k ∂μ, Tendsto (fun r => a.zoom μ k r (F.rightHook.direction v u z) -
      (Complex.I * momentumPair k u z) • a.zoom μ k r v) (𝓝[>] 0) (𝓝 0) := by
  filter_upwards [a.zoom_limit μ v] with k h
  have hs : Tendsto (fun r => ‖a.zoom μ k r v‖) (𝓝[>] 0)
      (𝓝 (Real.sqrt (a.density μ v k))) := by
    simpa only [Real.sqrt_sq (norm_nonneg _)] using h.sqrt
  exact a.zoom_action μ k u z (C := Real.sqrt (a.density μ v k)+1) (by positivity)
    (hs.eventually (ge_mem_nhds (lt_add_one _)))

#print axioms XuGap.MultipletLabels.zoom_action
#print axioms XuGap.MultipletLabels.zoom_direction

end XuGap
