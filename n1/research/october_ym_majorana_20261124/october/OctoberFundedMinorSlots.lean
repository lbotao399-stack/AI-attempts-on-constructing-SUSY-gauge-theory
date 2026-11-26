-- SPDX-License-Identifier: Apache-2.0
import YM.Independent.ConstructionRun

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.MinorSlots
open YM YM.Lattice YM.RG YM.Pressure YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open YM.Push.PriceCompiler YM.ConnectedActivityE6
open YM.PhysicalNext.Repeat.Daisy.Charity.RG12

theorem funded_volt {G : Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    let R := Independent.fundedRun g hb
    let a := R.alloy.B.a
    2 * Mercury.volt (a.clock.hatBeta m) (a.budget m).order (a.budget m).power ≤
      betaF G (a.clock.hatBeta m) (a.S.block m) := by
  intro R a
  obtain ⟨T, W, _, hf, _⟩ := (Independent.constructionRun g hb).choose_spec
  have hp := hf.silk _ _ (R.alloy.B.valid.pays m) _ (step_paid a m) 0 (Nat.zero_le _)
  let Z := a.params m
  let Q := R.kit.target (a.clock.J (m+1)) (a.clock.J m)
  let L := a.S.block m
  let x := a.clock.hatBeta m
  let y := betaF G x L
  have hm : Mallow.modest Q L Z 0 x := by
    dsimp only [L, Z, x]
    rw [params_eq R.alloy.B.valid m, YM.Push.PriceCompiler.block_eq R.alloy.B.valid m]
    exact hp
  have hL : 0 ≤ Real.log (L.val:ℝ) := Real.log_nonneg (by exact_mod_cast L.pos)
  have hy : 1 ≤ y := (a.fits.delayed m).le.trans (le_add_of_nonneg_right
    (mul_nonneg (Gauge.slopeConstant_pos g).le hL))
  have hg : 1 ≤ (Q.goal L x)⁻¹ := by
    rw [Target.goal, ←Real.rpow_neg (by exact (zero_lt_one.trans_le hy).le)]
    exact Real.one_le_rpow hy (neg_nonneg.mpr Q.stop.le)
  have hh : 1 ≤ Graces.host G Z 0 := by
    unfold Graces.host
    have := YM.Extra.Histories.Motion.orbitCost_one_le ((YM.Labels.frames G).level 0)
    exact le_add_of_nonneg_right (by positivity)
  have hv : 0 ≤ Mercury.volt x Z.order Z.power := by
    unfold Mercury.volt Blaze.March.shiftG YM.Push.AbsoluteSums.Reserves.polyPrice
    positivity
  have hc := (Graces.coin_pos G Z 0 L).le
  change (Graces.coinFee G Z 0 L + |2*(L.val:ℝ)^0 *
    (Mercury.volt x Z.order Z.power * (Q.goal L x)⁻¹)|)* Graces.host G Z 0 ≤ y at hm
  rw [pow_zero, mul_one, abs_of_nonneg (by positivity)] at hm
  change 2 * Mercury.volt x Z.order Z.power ≤ y
  calc
    _ ≤ 2*(Mercury.volt x Z.order Z.power * (Q.goal L x)⁻¹) := by
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hv hg) (by norm_num)
    _ ≤ _ := (le_add_of_nonneg_left hc).trans ((le_mul_of_one_le_right (by positivity) hh).trans hm)


/-- This conversion credit is purchased with the original stage pair and rolls. -/
theorem funded_credit {G : Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b) (m : ℕ) :
    let R := Independent.fundedRun g hb
    let a := R.alloy.B.a
    8 ≤ YM.AnalyticBridge.VerifiedReset.Time.credit G (a.params m) * Real.log (a.clock.hatBeta m) := by
  intro R a
  obtain ⟨T, W, _, hf, _⟩ := (Independent.constructionRun g hb).choose_spec
  let j := a.clock.J (m+1)
  let i := a.clock.J m
  have early := R.kit.pledging.conducts.hearing.early
  have hi := (early.agrees j i).2.2.nonneg
  have hp := early.pre j i (step_paid a m)
  have hfloor : (R.metals.p.floorL j : ℝ) ≤ (R.rolls.L j).val :=
    Nat.cast_le.mpr (R.rolls.large j).need
  have hL : ((R.rolls.L j).val:ℝ) ≤ Real.log (a.clock.hatBeta m) := by
    rw [← block_eq R.alloy.B.valid m]
    exact hf.paced.grade m
  have hpos := YM.AnalyticBridge.VerifiedReset.Time.credit_pos G (R.metals.p.profile i)
  rw [params_eq R.alloy.B.valid m]
  exact (show (8:ℝ) ≤ 8*R.kit.v j i by linarith).trans
    (hp.trans (mul_le_mul_of_nonneg_left (hfloor.trans hL) hpos.le))

end OctoberRecovery.MinorSlots
#print axioms OctoberRecovery.MinorSlots.funded_volt
#print axioms OctoberRecovery.MinorSlots.funded_credit
