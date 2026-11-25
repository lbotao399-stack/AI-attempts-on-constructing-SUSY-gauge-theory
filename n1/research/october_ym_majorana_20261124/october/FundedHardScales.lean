-- SPDX-License-Identifier: Apache-2.0
import FundedActivityTails
import YM.RemainderComparison.Beacon.Terms
import YM.UVExtension.Tide.Lagoon
import Mathlib.Analysis.PSeries

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.RG.Supply YM.AnalyticBridge.VerifiedReset YM.Progress.DirectedRecipe.Payments
open YM.PhysicalNext.Repeat.Legato YM.Next.Scheduling YM.Push.PriceCompiler Filter
open scoped Topology

private theorem hard_le_receipt {B : ℕ} {w a b κ : ℝ} (h : Rates B w a b κ) : a ≤ w := by
  apply le_trans _ h.returns
  unfold Bid.quote
  have hx : Real.exp κ * a ≤ inflation a b κ :=
    le_add_of_nonneg_right (mul_nonneg zero_le_two h.soft)
  have he := Real.add_one_le_exp (inflation a b κ)
  calc
    a = Real.exp (-κ) * (Real.exp κ * a) := by rw [Real.exp_neg, inv_mul_cancel_left₀ (Real.exp_pos _).ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hx, he]) (Real.exp_nonneg _)

/-- The purchased numerical gate holds even at the lower endpoint of its
enlarged band. Its soft reserve can be discarded before taking the physical band. -/
private theorem purchased_hard {G : YM.Gauge} (R : Run G) (m : ℕ) {β : ℝ}
    (hβ : inBand (R.alloy.B.a.clock.hatBeta (m+1)) β) :
    Time.forecastK R.alloy.B.a m R.kit.scout β ≤ R.alloy.B.a.clock.forcedAllowance m := by
  let a := R.alloy.B.a
  let j := a.clock.J (m+1)
  let i := a.clock.J m
  let p := a.budget m
  have step := step_paid a m
  have hs : R.metals.p.profile i = a.params m := (params_eq R.alloy.B.valid m).symm
  have hz : Time.Same (a.params m) p := ⟨rfl,rfl,rfl⟩
  obtain ⟨_,_,_,_,force,_,temp⟩ := Deployment.clock_eqns a.clock m
  have allow := R.kit.machine.shops _ _ (R.alloy.B.valid.pays m) _ step
  have gate := (allow p (hs.symm ▸ hz) rfl temp).2.2
  have bound : |(0:ℝ)| ≤ UVNext.CouplingReset.alphaBound R.rolls j := by
    rw [abs_zero]; exact add_nonneg (R.metals.p.profile j).drift_ge (abs_nonneg _)
  have ed := beta_eq R.alloy.B.valid m
  change a.clock.hatBeta (m+1) = a.clock.hatBeta m + G.slopeConstant * Real.log (R.rolls.L j).val at ed
  have in_gate : inBand (a.clock.hatBeta m + G.slopeConstant * Real.log (R.rolls.L j).val) β := by
    rw [← ed]
    exact hβ
  have prices := gate (R.kit.exchange j i) 0 0 β bound in_gate
  obtain ⟨_,κ,_,fees⟩ := prices.2.2.1.hard
  have final := (prices.2.2.2 (R.kit.machine.coverage j i step).1).2
  change (R.kit.scout j i).pair.strong (a.clock.hatBeta (m+1)) β ≤ a.clock.forcedAllowance m
  rw [ed,force]
  exact (hard_le_receipt fees).trans final

private theorem ratio_at {y β : ℝ} (hy : 0 < y) (hβ : 0 < β) :
    (Instrument.plain.t y / Clock.gap β)^2 = β/y * (Instrument.plain.P y)^2 := by
  unfold Instrument.t Clock.gap
  rw [div_inv_eq_mul, mul_pow, mul_pow, inv_pow, Real.sq_sqrt hy.le, Real.sq_sqrt hβ.le]
  ring

/-- The same C and r buy the quarter-band endpoint. Therefore the original
half-band bound costs at most the square of the coarse calendar allowance. -/
theorem hard_gaussian_square {G : YM.Gauge} (R : Run G) (m : ℕ) :
    let a := R.alloy.B.a
    let y := a.clock.hatBeta (m+1)
    let P := (R.kit.scout (a.clock.J (m+1)) (a.clock.J m)).pair
    P.C * Real.exp (-(P.r/2) * (Instrument.plain.P y)^2) ≤ (a.clock.forcedAllowance m)^2 := by
  intro a y P
  have hy : 0 < y := zero_lt_one.trans (a.fits.delayed _)
  have hq : inBand y (y/4) := ⟨le_rfl,by linarith only [hy]⟩
  have h := purchased_hard R m hq
  change P.C * Real.exp (-P.r * (Instrument.plain.t y / Clock.gap (y/4))^2) ≤ _ at h
  rw [ratio_at hy (by positivity), show (y/4)/y = 1/4 by field_simp] at h
  have hC : 1 ≤ P.C := le_max_left ..
  let u := Real.exp (-P.r * (1/4 * (Instrument.plain.P y)^2))
  have hU : 0 ≤ u := Real.exp_nonneg _
  have lifted : P.C*u^2 ≤ (P.C*u)^2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith only [hC, sq_nonneg (P.C-1)]) (sq_nonneg _)
  calc
    _ = P.C*u^2 := by
      unfold u
      rw [← Real.exp_nat_mul]
      congr 2
      push_cast
      ring
    _ ≤ _ := lifted.trans (pow_le_pow_left₀ (mul_nonneg P.C_nonneg hU) h 2)

/-- All true fine-band couplings of the selected run, with arbitrary cutoff
and period, have the same summable majorant. -/
theorem funded_hard_cap {G : YM.Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b)
    (N m p : ℕ) (hm : m < N) :
    let R := Independent.fundedRun g hb
    Time.forecastK R.alloy.B.a m R.kit.scout (R.family.path.β N p (m+1)) ≤
      (R.alloy.B.a.clock.forcedAllowance m)^2 := by
  intro R
  have band := (R.makes.wilson.represents N p (m+1) hm).band.1
  exact (strong_budget_on_band _ (zero_lt_one.trans (R.alloy.B.a.fits.delayed _)) band).trans
    (hard_gaussian_square R m)

/-- Every nonnegative polynomial moment of the fine inverse coupling remains
summable against this same envelope. -/
theorem hard_scale_summable {G : YM.Gauge} (g : G.Simple) (a : Levels G) (t : ℝ) (ht : 0 ≤ t) :
    Summable (fun m => (a.clock.hatBeta (m+1))^t * (a.clock.forcedAllowance m)^2) := by
  let c := G.slopeConstant * Real.log 3
  have hc : 0 < c := mul_pos (Gauge.slopeConstant_pos g) (Real.log_pos (by norm_num))
  have small := RemainderComparison.Beacon.force_by a g (t+2) (by linarith) 1 zero_lt_one
  have series := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left ((c^2)⁻¹)
  apply series.of_norm_bounded_eventually_nat
  filter_upwards [small,eventually_gt_atTop (0:ℕ)] with m he hm
  let y := a.clock.hatBeta (m+1)
  let w := a.clock.forcedAllowance m
  have hy : 0 < y := zero_lt_one.trans (a.fits.delayed _)
  have hw : 0 ≤ w := Real.exp_nonneg _
  have hw1 : w ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Real.exp_nonneg _) _))
  have hw2 : w^2 ≤ w := by nlinarith [mul_le_mul_of_nonneg_left hw1 hw]
  have step : c*(m:ℝ) ≤ y := by
    have hs := UVExtension.Tide.delay a.S (m+1)
    have hg := mul_le_mul_of_nonneg_left hs (Gauge.slopeConstant_pos g).le
    change _ ≤ a.clock.bar + G.slopeConstant*a.S.scale (m+1)
    dsimp [c]; push_cast at hg
    nlinarith only [hg,a.clock.bar_pos,hc]
  change y^(t+2) * w ≤ 1 at he
  rw [Real.rpow_add hy, Real.rpow_two] at he
  have product : (y^t*w^2)*(c*(m:ℝ))^2 ≤ 1 := calc
    _ ≤ (y^t*w)*y^2 := mul_le_mul (mul_le_mul_of_nonneg_left hw2 (Real.rpow_nonneg hy.le _))
      (pow_le_pow_left₀ (mul_nonneg hc.le (Nat.cast_nonneg _)) step 2) (sq_nonneg _)
      (mul_nonneg (Real.rpow_nonneg hy.le _) hw)
    _ ≤ 1 := by linarith only [he]
  change ‖y^t*w^2‖ ≤ (c^2)⁻¹ * ((m:ℝ)^2)⁻¹
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hy.le _) (sq_nonneg _)),
    ← mul_inv_rev, mul_comm ((m:ℝ)^2), ← mul_pow, ← one_div]
  exact (le_div_iff₀ (pow_pos (mul_pos hc (Nat.cast_pos.mpr hm)) 2)).mpr product

/-- The activity tails belong to the supplier connecting these same two
physical representatives. Its hard price is now independent of the cutoff and period. -/
theorem funded_hard_supplier {G : YM.Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b)
    (N m p : ℕ) (hm : m < N) :
    let R := Independent.fundedRun g hb
    ∃ l t Q, ∃ H : YM.PhysicalNext.Repeat.Mallow.Spring R.kit N m p l t Q, ∃ x ∈ Set.Icc l t,
      R.family.path.rep N p (m+1) = Q x ∧ R.family.path.rep N p m = H.result x ∧
      ActivityTails H.X' (H.V' x) (R.alloy.B.a.budget m) (Time.forecastE R.alloy.B.a m)
        ((R.alloy.B.a.clock.forcedAllowance m)^2) := by
  intro R
  obtain ⟨l,t,Q,H,x,hx,fine,coarse,tails,_⟩ := funded_activity_tails g hb N m p hm
  refine ⟨l,t,Q,H,x,hx,fine,coarse,tails.regular,?_⟩
  intro o d U
  exact Push.AbsoluteSums.budget_loosen (tails.forced o d U)
    (mul_le_mul_of_nonneg_left (funded_hard_cap g hb N m p hm) (Real.exp_nonneg _))

/-- The inner masses may depend on arbitrary choices of physical cutoffs,
periods, test fields and sites independently at every level. -/
theorem funded_hard_series {G : YM.Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b)
    (N p : ℕ → ℕ) (inside : ∀ m, m < N m) (t : ℝ) (ht : 0 ≤ t)
    (u : ℕ → ℝ) (hu : ∀ m, 0 ≤ u m)
    (bounded : let R := Independent.fundedRun g hb
      ∀ m, u m ≤ Time.forecastK R.alloy.B.a m R.kit.scout (R.family.path.β (N m) (p m) (m+1))) :
    let R := Independent.fundedRun g hb
    Summable (fun m => (R.alloy.B.a.clock.hatBeta (m+1))^t * u m) := by
  intro R
  have hy (m : ℕ) : 0 ≤ (R.alloy.B.a.clock.hatBeta (m+1))^t :=
    Real.rpow_nonneg (zero_lt_one.trans (R.alloy.B.a.fits.delayed _)).le _
  exact (hard_scale_summable g R.alloy.B.a t ht).of_nonneg_of_le
    (fun m => mul_nonneg (hy m) (hu m)) (fun m => mul_le_mul_of_nonneg_left
      ((bounded m).trans (funded_hard_cap g hb (N m) m (p m) (inside m))) (hy m))

end OctoberRecovery

#print axioms OctoberRecovery.hard_gaussian_square
#print axioms OctoberRecovery.funded_hard_cap
#print axioms OctoberRecovery.hard_scale_summable
#print axioms OctoberRecovery.funded_hard_supplier
#print axioms OctoberRecovery.funded_hard_series
