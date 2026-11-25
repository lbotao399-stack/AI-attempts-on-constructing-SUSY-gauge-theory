-- SPDX-License-Identifier: Apache-2.0
import YM.Independent.ConstructionRun

set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

namespace OctoberRecovery
open YM YM.Integration YM.PhysicalNext YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open YM.PhysicalNext.Repeat.Daisy.Charity.RG12 YM.RG YM.RG.Supply Filter

/-- Select the sheet and component recipe before the rolls. Build the run on
the purchased levels and retain its clock, treasury and common-period data. -/
theorem select_wilson_run {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b)
    {Λ : Levels G → Prop} (hΛ : R2I.EventuallyPaid Λ) :
    ∃ (R : Run G) (T : Campaign R) (_ : Campaign.Pillars R T),
      R.family.path.levels.clock.kernel.penalty = b ∧ R2I.Funded (garment10 G) R T ∧
      ActualRunNativeComponentRecipe.Attached R ∧ Λ R.family.path.levels ∧
      CalendarTreasuryPurchase.TreasuryFunded R.family.path.levels ∧
      CommonPeriodPurchase.Funded R.metals.K R.metals.O R.family.path.levels ∧
      (∀ j, j ≤ (R.family.path.levels.clock.stage j).order ∧
        j ≤ (R.family.path.levels.clock.stage j).power) ∧
      R.family.path.levels.clock.factor = R.rolls.L := by
  let Ω := (RiderResourceDynamics.defaultDynamics G).cultivate
  let custody := CustodyR.minted G
  let Q (i : ℕ) := i + 2
  obtain ⟨s, quote, recipe, floor, M, P, A, X, Y, K, band,
    baseFloor, recipeFloor, sheet, prices, numeric, post, stage, orders,
    cadre, amplify, wild, penalty, paced, stoves, fixed, tic, frame, extras, accord,
    halo, clockRequest, treasury, period, attentive, _, _, _, _, _, plato, θ,
    items, pays, spire, support, step, v, paint, canyon⟩ :=
    R2I.RG05Joint.allFactorWithTreasuryPeriod_preselected_quote_orders_postnumeric
      (Ω := Ω) (ℋ := custody) hG hb (garment10 G) Q (fun i j h => Nat.add_le_add_right h _)
      (fun i => Nat.le_add_left ..) Λ hΛ (fun s (_ : Precision.MapPrices) => NativeComponentRecipe.Choice s)
      (fun s _ => NativeComponentRecipe.available hG s)
      NativeComponentRecipe.floor NativeComponentRecipe.numeric ActualRunNativeComponentRecipe.postnumeric
  obtain ⟨R, T, metals, locrian, realWild, ⟨W⟩, levels, realAccord, realExtras,
    realAttentive, realFixed, logCopy, realFrame, realTableau, _, sky⟩ :=
    R2I.RG05Joint.engageWithCustodyMetals (Ω := Ω) (ℋ := custody) hG (garment10 G) (q := Q)
      (tendsto_atTop_mono (f := id) (fun i => Nat.le_add_right ..) tendsto_id)
      attentive accord extras frame fixed plato cadre amplify wild θ v items pays spire paint support step canyon
  rw [← levels] at penalty paced stoves tic halo clockRequest treasury period numeric post stage
  have realSheet : R.metals.p = ThroughLaunch.raise s floor := by rw [metals]; exact sheet
  have realPrices : R.metals.K = ThroughLaunch.raging s quote := by rw [metals]; exact prices
  refine ⟨R, T, W, penalty, ?_, ?_, clockRequest, treasury, ?_, ?_, R.alloy.B.valid.lengths⟩
  · exact { localBudget := realExtras.original, attentive := realAttentive, logCopy := logCopy,
            locrian := locrian, wild := realWild, silk := realFrame, poly := realAccord,
            fixed := realFixed, tic := tic, halo := halo, paced := paced, stoves := stoves,
            hasSky := ⟨v, realTableau, sky⟩ }
  · exact ⟨s, quote, recipe, floor, baseFloor, recipeFloor, realSheet, realPrices, numeric, post, stage,
      ActualRunNativeComponentRecipe.on_run R s quote recipe floor realSheet realPrices recipeFloor stage⟩
  · rw [metals]; exact period
  · have clockStage : R.family.path.levels.clock.stage = R.metals.p.profile := R.alloy.B.valid.stage
    rw [clockStage, metals]
    exact orders

/-- Projection onto precisely the October selection predicate. -/
theorem source_run_selection {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b) :
    ∃ (R : Run G) (T : Campaign R) (_ : Campaign.Pillars R T),
      R.family.path.levels.clock.kernel.penalty = b ∧ R2I.Funded (garment10 G) R T ∧
      ActualRunNativeComponentRecipe.Attached R := by
  have paid : R2I.EventuallyPaid (fun _ : Levels G => True) :=
    fun _ _ _ V => ⟨V, Push.PriceCompiler.DelayLe.refl _, by intros; trivial⟩
  obtain ⟨R, T, W, penalty, funded, attached, _⟩ := select_wilson_run hG hb paid
  exact ⟨R, T, W, penalty, funded, attached⟩

/-- Both applications of choice have the same existential predicate. -/
theorem source_run_selection_eq {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b) :
    (source_run_selection hG hb).choose = Independent.fundedRun hG hb := rfl

/-- The actual shot inverse coupling pays half the full post-length native
bill on every represented level, for the same preselected component recipe. -/
theorem native_bill_on_history {G : Gauge} (R : Run G) (attached : ActualRunNativeComponentRecipe.Attached R) :
    ∃ (s : Sheet G) (T : Precision.MapPrices) (C : NativeComponentRecipe.Choice s),
      R.family.path.levels.clock.kernel = s.kernel ∧ R.family.path.levels.clock.stage = s.profile ∧
      NativeComponentRecipe.Realized s T C R.family.path.levels R.alloy.B.M ∧
      ∀ (N p m : ℕ), m ≤ N →
        NativeComponentRecipe.post s T C (fun i => (R.family.path.levels.clock.factor i).val)
          (R.family.path.levels.clock.J (m + 1)) ≤ 2 * R.family.path.β N p m := by
  obtain ⟨s, T, C, _, _, _, sheet, _, _, _, stage, realized⟩ := attached
  refine ⟨s, T, C, ?_, ?_, realized, ?_⟩
  · calc
      _ = R.metals.p.kernel := R.alloy.B.valid.kernel
      _ = s.kernel := by rw [sheet]
  · calc
      _ = R.metals.p.profile := R.alloy.B.valid.stage
      _ = s.profile := by rw [sheet]
  · intro N p m hm
    apply (stage m).trans
    have lower : R.family.path.levels.clock.hatBeta m / 2 ≤ R.family.path.β N p m :=
      (R.makes.wilson.represents N p m hm).band.1
    linarith only [lower]

end OctoberRecovery

#print axioms OctoberRecovery.select_wilson_run
#print axioms OctoberRecovery.source_run_selection
#print axioms OctoberRecovery.source_run_selection_eq
#print axioms OctoberRecovery.native_bill_on_history
