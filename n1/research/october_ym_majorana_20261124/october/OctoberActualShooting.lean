-- SPDX-License-Identifier: Apache-2.0
import YM.Independent.ConstructionRun
import YM.FullVolume.Gain.Quotes
import YM.UVExtension.Tide.Lagoon
import Mathlib.Analysis.PSeries

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Shooting
open YM RG YM.PhysicalNext YM.PhysicalNext.Repeat Filter
open AnalyticBridge VerifiedReset Next.Scheduling FullVolume.Amp Jams Pass Muse Legato
open Clock Instrument

theorem actual_nonneg {G : Gauge} (a : Levels G) {v : ℝ} (hv : 0 ≤ v) (i : ℕ) :
    0 ≤ stow a v i := by
  unfold stow fn chores
  exact mul_nonneg zero_le_two (div_nonneg (mul_nonneg hv (mul_nonneg (Time.credit_pos ..).le
    (Real.rpow_nonneg (gp (zero_lt_one.trans (a.fits.delayed i))).le _))) (sq_nonneg _))

/-- The scalar allowance on the given calendar, with its original squared
    monitor retained and without any condition on the choice of stages. -/
theorem actual_charge {G : Gauge} (a : Levels G) (v : ℝ) (i : ℕ) :
    let x := a.clock.hatBeta i
    stow a v i * (plain.P x)^2 = (2*v*Time.credit G (a.params i))*x^(-(1/10):ℝ) := by
  intro x
  have hx : 0 < x := zero_lt_one.trans (a.fits.delayed i)
  have hg := gp hx
  have hp : 0 < plain.P x := Real.exp_pos _
  have hδ : δE x = x^(-(1/10):ℝ)*(gap x)^2 := by
    unfold δE
    rw [Muse.hip hx, ← Real.rpow_mul hx.le, pow_two, ← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  unfold stow fn
  rw [show (a.budget i).threshold = plain.t x from (Deployment.clock_eqns a.clock i).2.2.2.2.2.2]
  change 2*(v*(Time.credit G (a.params i)*δE x)/(gap x*plain.P x)^2)*(plain.P x)^2 = _
  rw [hδ]
  field_simp [hg.ne', hp.ne']

theorem actual_price {G : Gauge} (a : Levels G) {v : ℝ} (hv : 0 ≤ v) (i : ℕ) :
    stow a v i ≤ (v/32)*(a.clock.hatBeta i)^(-(1/10):ℝ) := by
  let x := a.clock.hatBeta i
  have hx : 0 < x := zero_lt_one.trans (a.fits.delayed i)
  have hp : 1 ≤ plain.P x := by
    unfold Instrument.P Clock.watch Instrument.plain
    exact Real.one_le_exp (by dsimp; rw [show (2:ℝ)=((2:ℕ):ℝ) from rfl, Real.rpow_natCast]; positivity)
  calc
    _ ≤ stow a v i * (plain.P x)^2 := le_mul_of_one_le_right (actual_nonneg a hv i) (one_le_pow₀ hp)
    _ = (2*v*Time.credit G (a.params i))*x^(-(1/10):ℝ) := actual_charge a v i
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx.le _)
      calc
        2*v*Time.credit G (a.params i) ≤ (2*v)*(64:ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (Time.authorized ..).1 (mul_nonneg zero_le_two hv)
        _ = v/32 := by ring

theorem actual_relative {G : Gauge} (g : G.Simple) (a : Levels G) {v : ℝ} (hv : 0 ≤ v) (i : ℕ) :
    stow a v i / brace a (i+1) ≤ (v/32)*(a.clock.hatBeta i)^(-(171/160):ℝ) := by
  let x := a.clock.hatBeta i
  have hx : 0 < x := zero_lt_one.trans (a.fits.delayed i)
  have inc : x^(31/32:ℝ) ≤ brace a (i+1) := by
    rw [brace, Muse.clipS (zero_lt_one.trans (a.fits.delayed _))]
    exact Real.rpow_le_rpow hx.le (WilsonBulk.Parapet.Agenda.hat_mobile a g (Nat.le_succ i)) (by norm_num)
  calc
    _ ≤ ((v/32)*x^(-(1/10):ℝ))/x^(31/32:ℝ) :=
      div_le_div₀ (mul_nonneg (div_nonneg hv (by norm_num)) (Real.rpow_nonneg hx.le _))
        (actual_price a hv i) (Real.rpow_pos_of_pos hx _) inc
    _ = _ := by rw [mul_div_assoc, ← Real.rpow_sub hx]; norm_num [x]

theorem actual_campaign_pay {G : Gauge} {R : Run G} (T : Campaign R) :
    0 < T.pay ∧ T.pay ≤ (1/256:ℝ) := by
  refine ⟨T.gains.Saved.eta, ?_⟩
  linarith only [T.gains.earn, (show glint=(1/128:ℝ) from rfl)]

/-- The relative scalar allowances are summable on every original calendar. -/
theorem actual_summable {G : Gauge} (g : G.Simple) (a : Levels G) {v : ℝ} (hv : 0 ≤ v) :
    Summable (fun i : ℕ => stow a v i / brace a (i+1)) := by
  let c := G.slopeConstant * Real.log 3
  have hc : 0 < c := mul_pos (Gauge.slopeConstant_pos g) (Real.log_pos (by norm_num))
  have series : Summable (fun i : ℕ =>
      ((v/32)*c^(-(171/160):ℝ)) * (i:ℝ)^(-(171/160):ℝ)) :=
    (Real.summable_nat_rpow.mpr (show (-(171/160):ℝ) < -1 by norm_num)).mul_left _
  apply series.of_norm_bounded_eventually_nat
  filter_upwards [eventually_gt_atTop (0:ℕ)] with i hi
  have hstep : c*(i:ℝ) ≤ a.clock.hatBeta i := by
    have hg := mul_le_mul_of_nonneg_left (UVExtension.Tide.delay a.S i)
      (Gauge.slopeConstant_pos g).le
    change c*(i:ℝ) ≤ a.clock.bar + G.slopeConstant*a.S.scale i
    dsimp only [c]
    nlinarith only [hg, a.clock.bar_pos]
  have hx : 0 < a.clock.hatBeta (i+1) := zero_lt_one.trans (a.fits.delayed _)
  have hden : 0 ≤ brace a (i+1) := (mul_pos (Pass.widthP hx) hx).le
  change ‖stow a v i / brace a (i+1)‖ ≤ _
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (actual_nonneg a hv i) hden)]
  calc
    _ ≤ (v/32)*(a.clock.hatBeta i)^(-(171/160):ℝ) := actual_relative g a hv i
    _ ≤ (v/32)*(c*(i:ℝ))^(-(171/160):ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos (mul_pos hc (Nat.cast_pos.mpr hi)) hstep (by norm_num))
      (div_nonneg hv (by norm_num))
    _ = _ := by rw [Real.mul_rpow hc.le (Nat.cast_nonneg i)]; ring


/-- The campaign chosen by the frozen construction has these bounds and
    its funded cutoff convergence on that same run. -/
theorem actual_funded_run {G : Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b) :
    let R := Independent.fundedRun g hb
    let T : Campaign R := (Independent.constructionRun g hb).choose_spec.choose
    T.Winter ∧ Summable (fun i : ℕ => stow R.alloy.B.a T.pay i / brace R.alloy.B.a (i+1)) := by
  intro R T
  obtain ⟨_, _, hf, _⟩ := (Independent.constructionRun g hb).choose_spec.choose_spec
  exact ⟨T.offers hf.locrian hf.wild, actual_summable g R.alloy.B.a (actual_campaign_pay T).1.le⟩

end OctoberRecovery.Shooting

#print axioms OctoberRecovery.Shooting.actual_nonneg
#print axioms OctoberRecovery.Shooting.actual_charge
#print axioms OctoberRecovery.Shooting.actual_price
#print axioms OctoberRecovery.Shooting.actual_relative
#print axioms OctoberRecovery.Shooting.actual_campaign_pay

#print axioms OctoberRecovery.Shooting.actual_summable
#print axioms OctoberRecovery.Shooting.actual_funded_run
