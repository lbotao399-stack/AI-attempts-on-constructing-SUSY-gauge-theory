import PriceMonth
import YM.Extra.WILSON_STARTUP.Clock

/-! The forced-packet estimate in the actual Month budgets, with a fixed extra cost. -/
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 700000

namespace Paper.Occupied
open YM YM.WilsonStartup YM.WilsonStartup.Start Filter ConnectedCutoff
noncomputable section

/-- Even the unquoted packet mass is eventually below the native forced allowance. -/
theorem price_packet_decay (m : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      Real.exp (Timing.quota (Real.log x)) - 1 ≤ Timing.normK (Real.log x) ∧
      Timing.normK (Real.log x) ≤ ε / x ^ m := by
  have aux : ∀ᶠ s : ℝ in atTop, Real.exp (Timing.quota s) - 1 ≤ Timing.normK s ∧
      Timing.normK s ≤ ε / Real.exp s ^ m := by
    filter_upwards [Timing.hard_growth 2, eventually_ge_atTop (2 : ℝ),
      eventually_ge_atTop ((m : ℝ) + 1), eventually_ge_atTop (-Real.log ε)]
      with s hs h2 hm heps
    let u := Real.exp (Real.log s ^ 2 / 5)
    have hs0 : 0 ≤ s := le_trans zero_le_two h2
    have hu : 2 ≤ u := by
      change s ^ 2 ≤ u at hs
      exact le_trans (by norm_num : (2:ℝ) ≤ 2 ^ 2) ((pow_le_pow_left₀ zero_le_two h2 2).trans hs)
    have hu0 : 0 < u := Real.exp_pos _
    have hM : 4*u ≤ Timing.M s := by
      have h4 : 4 ≤ u ^ 4 :=
        (by norm_num : (4:ℝ) ≤ 2 ^ 4).trans (pow_le_pow_left₀ zero_le_two hu 4)
      refine (mul_le_mul_of_nonneg_right h4 hu0.le).trans_eq ?_
      rw [← pow_succ]
      unfold u Timing.M
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    constructor
    · have hq : 0 ≤ Timing.quota s := (Real.exp_pos _).le
      have hsmall : |Timing.quota s| ≤ 1 := by
        rw [abs_of_nonneg hq,Timing.quota,Real.exp_le_one_iff]
        linarith only [hM,hu0]
      calc
        _ ≤ 2 * Timing.quota s := by
          simpa only [abs_of_nonneg hq] using
            (le_abs_self _).trans (Real.abs_exp_sub_one_le hsmall)
        _ ≤ Real.exp 1 * Timing.quota s :=
          mul_le_mul_of_nonneg_right (by linarith only [Real.add_one_le_exp (1:ℝ)]) hq
        _ ≤ _ := by
          rw [Timing.quota,← Real.exp_add,Timing.normK,Real.exp_le_exp]
          change 1 + -Timing.M s / 2 ≤ -u
          linarith only [hM,hu]
    · rw [Timing.normK,le_div_iff₀ (pow_pos (Real.exp_pos s) m),← Real.exp_nat_mul,
        ← Real.exp_add,← Real.le_log_iff_exp_le he]
      nlinarith only [hs,heps,mul_le_mul_of_nonneg_right hm hs0]
  filter_upwards [Real.tendsto_log_atTop.eventually aux,eventually_gt_atTop (0:ℝ)]
    with x h hx
  rwa [Real.exp_log hx] at h

/-- The fixed charge fits even before spending any of the reserve κ. -/
theorem price_loan (c : RG.Clip) (hc : c.direct ≤ 1) (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, ∀ a : RG.BudgetPoint, a.threshold = scaleRadius x →
      a.B = Pressure.radiusB x → a.supportExponent = 1 →
      Decent c a ∧ ∃ σ κ γ : ℝ, Loan a (x/2) σ κ γ ∧ 24*M ≤ κ ∧
        κ + σ + 24*M ≤ x/2 * gain a ∧
        Bid.quote κ (Real.exp γ - 1) ≤ Timing.normK (Real.log x) ∧
        Real.exp γ - 1 ≤ Timing.normK (Real.log x) ∧ Timing.normK (Real.log x) ≤ ε / x := by
  filter_upwards [eventually_gt_atTop (0:ℝ), Real.tendsto_log_atTop.eventually (Timing.loan 1),
    Real.tendsto_log_atTop.eventually (Timing.cut c),
    Real.tendsto_log_atTop.eventually (Timing.nballs.eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (Timing.growing.eventually_ge_atTop (24*M)),
    Real.tendsto_log_atTop.eventually (Timing.growing.eventually_ge_atTop (96/share)),
    price_packet_decay 1 he] with x hx hl hcut hB hM hshare hdec
  intro a ht hb ha
  have hballs : a.B = Timing.balls (Real.log x) := hb
  have ht' : a.threshold = Timing.temp (Real.log x) := by
    rw [ht,scaleRadius,Real.rpow_def_of_pos hx,← Real.exp_add,Timing.temp]
    congr 1
    ring
  have hd : Decent c a := by
    refine ⟨hc,?_,?_⟩
    · rw [hballs]; exact hB
    · rw [ht',hballs]; exact hcut
  obtain ⟨hloan,hquote⟩ := hl a ht' hballs ha
  rw [Real.exp_log hx] at hloan
  rw [pow_one] at hdec
  refine ⟨hd,_,_,_,hloan,hM,?_,hquote,hdec⟩
  have hsq : x * a.threshold ^ 2 = Timing.M (Real.log x) ^ 2 := by
    rw [ht,← hidden_temp hx.le,Pressure.temp,mul_pow,inv_pow,Real.sq_sqrt hx.le,
      ← mul_assoc,mul_inv_cancel₀ hx.ne',one_mul,Timing.M]
  have hp : 0 < Timing.M (Real.log x) := Real.exp_pos _
  have hr := mul_le_mul_of_nonneg_left ((div_le_iff₀ share_pos).mp hshare) hp.le
  calc
    _ ≤ 3 * Timing.M (Real.log x) := by linarith only [hM]
    _ ≤ Timing.M (Real.log x) ^ 2 * (share / 32) := by nlinarith only [hr]
    _ = x/2 * gain a := by rw [← hsq,gain]; ring

open YM.CF YM.Lattice YM.Wilson YM.CF.Cube YM.CF.Vale YM.CF.Thera
open YM.CF.Paige YM.CF.Vale.Grace YM.CF.Skye YM.CF.Scree YM.CF.Spire YM.CF.Peaks

variable {K : Pressure.Teller SU.group} {R : RG.Patch} {L : Precision.ChartRatio SU.group}
    {V : Grace K R L} {δ : ℝ} {B : Side} {U : Grasp V.U B δ}

/-- Uniform in the schedule, with the top level charged to the preceding mesh step. -/
theorem price_loan_month (W : GivenX V U) {x : ℝ} (hx : 0 < x)
    (hc : K.top.clip.direct ≤ 1) (M : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ (n : ℕ) (T : Month x 1 6 2 n V W),
      Decent K.top.clip (T.a (i+1)) ∧ ∃ σ κ γ : ℝ,
        Loan (T.a (i+1)) (hat R.L x (i+1)/2) σ κ γ ∧ 24*M ≤ κ ∧
        κ + σ + 24*M ≤ hat R.L x (i+1)/2 * WilsonStartup.gain (T.a (i+1)) ∧
        Bid.quote κ (Real.exp γ - 1) ≤ Timing.normK (Real.log (hat R.L x (i+1))) ∧
        Real.exp γ - 1 ≤ ε * meshSmallness R.L x i := by
  have hpos : 0 < billX R.L := mul_pos (Gauge.slopeConstant_pos yet_one)
    (Real.log_pos (by exact_mod_cast (show 1 < R.L.val from lt_of_lt_of_le (by decide) R.coarse)))
  have hle : ∀ᶠ j : ℕ in atTop, billX R.L * j ≤ hat R.L x j :=
    Eventually.of_forall fun j => by rw [mul_comm]; exact le_add_of_nonneg_left hx.le
  have ht := (tendsto_atTop_mono' atTop hle
    (tendsto_natCast_atTop_atTop.const_mul_atTop hpos)).comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (price_loan K.top.clip hc M he)] with i hi
  intro n T
  obtain ⟨hth,hB,ha,_,_⟩ := T.boot (i+1)
  have hrad := hth.trans (hidden_temp (hx.le.trans (crown R.L x (i+1))))
  obtain ⟨hd,σ,κ,γ,hl,hm,hs,hq,hk,hdc⟩ := hi (T.a (i+1)) hrad hB ha
  have hsmall := mul_le_mul_of_nonneg_left (meshSmallness_lower R.L hx i) he.le
  rw [mul_one_div] at hsmall
  exact ⟨hd,σ,κ,γ,hl,hm,hs,hq,hk.trans (hdc.trans hsmall)⟩

end
end Paper.Occupied
