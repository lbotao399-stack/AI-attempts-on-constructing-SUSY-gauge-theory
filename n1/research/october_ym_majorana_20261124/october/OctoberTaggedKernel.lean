-- SPDX-License-Identifier: Apache-2.0
import OctoberOutputComparison

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.Lattice YM.Wilson MeasureTheory
open scoped BigOperators

variable {c f : Side} (S : StepData c f) {G : Gauge}

theorem price_weight_joint :
    Continuous (fun p : ℝ × G.El => S.penaltyWeight p.1 p.2) := by
  unfold StepData.penaltyWeight
  fun_prop

theorem recovered_penaltyWeight_cont (β : ℝ) : Continuous (S.penaltyWeight (G := G) β) := by
  have pair : Continuous (fun u : G.El => (β, u)) := continuous_const.prodMk continuous_id
  exact (price_weight_joint (G := G) S).comp pair

/-- The original one-link Haar normalizer has an explicit strictly positive lower bound
    for both signs of the stiffness. -/
theorem penaltyZ_floor (β : ℝ) :
    Real.exp (- (|β * S.kernel.penalty| * 2)) ≤ S.penaltyZ β G := by
  have hi := (recovered_penaltyWeight_cont S (G := G) β).integrable_of_hasCompactSupport
    (μ := G.probHaar) (HasCompactSupport.of_compactSpace _)
  have hl (u : G.El) : Real.exp (- (|β * S.kernel.penalty| * 2)) ≤ S.penaltyWeight β u := by
    apply Real.exp_le_exp.mpr
    have h := G.price_range u
    have h' := (mul_le_mul_of_nonneg_right (le_abs_self (β * S.kernel.penalty)) h.1).trans
      (mul_le_mul_of_nonneg_left h.2 (abs_nonneg _))
    linarith only [h']
  unfold StepData.penaltyZ
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono (integrable_const _) hi hl

theorem recovered_penaltyZ_pos (β : ℝ) : 0 < S.penaltyZ β G :=
  (Real.exp_pos _).trans_le (penaltyZ_floor S β)

private theorem expand_meas (x : Site f) : Measurable (fun U : Config G f => expandAt x U) := by
  have h : Continuous (fun U : Config G f => expandAt x U) := by unfold expandAt; fun_prop
  exact h.measurable

theorem frame_with_mass (h : S.patch.Branches S.kernel G) (t : S.SitesChoice) (x : Site c) :
    Measurable (fun U : Config G f =>
      (S.frames U t x, S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) (t x))) :=
  ((S.patch.frame_meas h (t x)).prodMk (S.patch.frameMass_meas (t x))).comp (expand_meas _)

theorem recovered_frames_meas (h : S.patch.Branches S.kernel G) (t : S.SitesChoice) (x : Site c) :
    Measurable fun U : Config G f => S.frames U t x :=
  (frame_with_mass S h t x).fst

theorem recovered_connector_meas (h : S.patch.Branches S.kernel G) (t : S.SitesChoice)
    (e : Edge (Site c)) : Measurable fun U : Config G f => S.connector U t e := by
  apply measurable_pi_lambda
  intro i
  have atSite (x : Site c) : Measurable (fun U : Config G f => S.frames U t x i) :=
    (measurable_pi_apply i).comp (recovered_frames_meas S h t x)
  exact ((atSite e.1).mul ((continuous_travel _ _).measurable.comp (expand_meas _))).mul
    (atSite (e.1 + step e.2)).inv

/-- A single bond supplies its predicted link and its conditional probability together. -/
theorem predictor_with_mass (h : S.patch.Branches S.kernel G) (t : S.Choices) (e : Edge (Site c)) :
    Measurable (fun U : Config G f => (S.prediction U t e,
      S.patch.predictorMass S.kernel (S.connector U t.1 e) (t.2 e))) :=
  ((S.patch.predict_meas h (t.2 e)).prodMk (S.patch.predictorMass_meas (t.2 e))).comp
    (recovered_connector_meas S h t.1 e)

theorem recovered_prediction_meas (h : S.patch.Branches S.kernel G) (t : S.Choices) :
    Measurable fun U : Config G f => S.prediction U t :=
  measurable_pi_lambda _ fun e => (predictor_with_mass S h t e).fst

theorem recovered_likelihood_meas (h : S.patch.Branches S.kernel G) (t : S.Choices) :
    Measurable fun U : Config G f => S.likelihood U t :=
  (Finset.measurable_fun_prod _ fun x _ => (frame_with_mass S h t.1 x).snd).mul
    (Finset.measurable_fun_prod _ fun e _ => (predictor_with_mass S h t e).snd)

theorem recovered_likelihood_pos (U : Config G f) (t : S.Choices) : 0 ≤ S.likelihood U t := by
  have hf (x : Site c) : 0 ≤ S.patch.frameMass S.kernel (expandAt (S.ratio.embed x) U) (t.1 x) := by
    unfold Patch.frameMass
    split <;> positivity
  have hb (e : Edge (Site c)) : 0 ≤ S.patch.predictorMass S.kernel (S.connector U t.1 e) (t.2 e) := by
    unfold Patch.predictorMass
    split <;> first | positivity | exact S.patch.weight_nonneg _
  exact mul_nonneg (Finset.prod_nonneg fun x _ => hf x) (Finset.prod_nonneg fun e _ => hb e)

theorem recovered_noise_cont (β : ℝ) :
    Continuous fun p : Config G c × Config G c => S.noise β p.1 p.2 := by
  unfold StepData.noise
  apply continuous_finsetProd
  intro e _
  have link : Continuous (fun p : Config G c × Config G c => p.2 e * (p.1 e)⁻¹) := by fun_prop
  exact ((recovered_penaltyWeight_cont S β).comp link).const_mul _

theorem recovered_noise_integrable (β : ℝ) (Q : Config G c) :
    Integrable (S.noise β Q) (prior G c) := by
  letI : IsProbabilityMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasure (prior G c) := by infer_instance
  letI : IsFiniteMeasureOnCompacts (prior G c) := ⟨fun {_} _ => measure_lt_top _ _⟩
  have hc : Continuous (S.noise β Q) := by unfold StepData.noise StepData.penaltyWeight; fun_prop
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Mix any measurable tag-dependent real observation of the prediction and output. -/
theorem tagged_observation_meas (h : S.patch.Branches S.kernel G)
    (F : S.Choices → Config G c × Config G c → ℝ) (hf : ∀ t, Measurable (F t)) :
    Measurable (fun p : Config G f × Config G c =>
      ∑ t, S.likelihood p.1 t * F t (S.prediction p.1 t, p.2)) := by
  apply Finset.measurable_fun_sum
  intro t _
  have q : Measurable (fun p : Config G f × Config G c => S.prediction p.1 t) :=
    (recovered_prediction_meas S h t).comp measurable_fst
  exact ((recovered_likelihood_meas S h t).comp measurable_fst).mul ((hf t).comp (q.prodMk measurable_snd))

theorem recovered_density_meas (h : S.patch.Branches S.kernel G) (β : ℝ) :
    Measurable fun p : Config G f × Config G c => S.density β p.1 p.2 :=
  tagged_observation_meas S h (fun _ p => S.noise β p.1 p.2)
    (fun _ => (recovered_noise_cont S (G := G) β).measurable)

#print axioms price_weight_joint
#print axioms recovered_penaltyWeight_cont
#print axioms penaltyZ_floor
#print axioms recovered_penaltyZ_pos
#print axioms frame_with_mass
#print axioms recovered_frames_meas
#print axioms recovered_connector_meas
#print axioms predictor_with_mass
#print axioms recovered_prediction_meas
#print axioms recovered_likelihood_meas
#print axioms recovered_likelihood_pos
#print axioms recovered_noise_cont
#print axioms recovered_noise_integrable
#print axioms tagged_observation_meas
#print axioms recovered_density_meas
end OctoberRecovery
