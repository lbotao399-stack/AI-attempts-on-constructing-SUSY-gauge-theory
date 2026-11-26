-- SPDX-License-Identifier: Apache-2.0
import OctoberSelection
import YM.FullVolume.Gain.Quotes

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Shooting
open YM YM.PhysicalNext YM.PhysicalNext.Repeat
open Function Filter Set Lattice RG Pressure Tree Wilson Finset
open Push Push.AbsoluteSums Precision Exterior Next.Fluctuations SectorMeasure Work.E03 Work.F03
open ConnectedActivityE6 Channel Oriented SliceRows Control Window Coat DataKernel Animals
open MeasureTheory ProbabilityTheory Gas Ursell Trees Blaze March
open AnalyticBridge VerifiedReset Collection Quotes Next.Scheduling Extra.Iteration Song Geo RG.Shoot
open Height Input Org Supply Pane Slide
open Push.PriceCompiler Progress.DirectedRecipe Jams Apse Empire Time Roof Chord Ovens
open FullVolume.Ray FullVolume.Urns FullVolume.Amp Pass Tent
open Clock Instrument Legato Muse
open scoped Topology

/-- Each fixed stage can pay its unit scalar charge with the inverse sixteenth
    power of the reference coupling. -/
theorem unit_stage {G : Gauge} (C : RG.Stage) :
    ∀ᶠ x : ℝ in atTop, 2 * (chores G C 1 x / (plain.t x)^2) ≤ x^(-(1/16):ℝ) := by
  have tends := tendsto_rpow_atTop (show (0:ℝ)<3/80 by norm_num)
  filter_upwards [tends.eventually_ge_atTop (2*Time.credit G C), eventually_gt_atTop (3:ℝ)] with x hc hx
  have hp : 0 < x := by linarith only [hx]
  have hgap := gp hp
  have hP : 1 ≤ plain.P x := by
    unfold Instrument.P Clock.watch Instrument.plain
    exact Real.one_le_exp (by dsimp; rw [show (2:ℝ)=((2:ℕ):ℝ) from rfl, Real.rpow_natCast]; positivity)
  have nonneg : 0 ≤ 2*chores G C 1 x := by
    unfold chores
    exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (mul_nonneg (Time.credit_pos ..).le (Real.rpow_nonneg hgap.le _)))
  rw [← mul_div_assoc]
  calc
    _ ≤ 2*chores G C 1 x/(gap x)^2 := div_le_div_of_nonneg_left nonneg (pow_pos hgap 2)
      (pow_le_pow_left₀ hgap.le (le_mul_of_one_le_right hgap.le hP) 2)
    _ = (2*Time.credit G C)*x^(-(1/10):ℝ) := by
      unfold chores δE
      rw [Muse.hip hp,← Real.rpow_mul hp.le,pow_two,← Real.rpow_add hp,
        div_eq_iff (Real.rpow_pos_of_pos hp _|>.ne'),mul_assoc (2*Time.credit G C),← Real.rpow_add hp]
      norm_num
      ring
    _ ≤ x^(3/80:ℝ)*x^(-(1/10):ℝ) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hp.le _)
    _ = _ := by rw [← Real.rpow_add hp]; norm_num

/-- The post-length purchase depends only on the levels and precedes the
    selection of a campaign, a torus or a successful trial. -/
theorem unit_paid {G : Gauge} :
    R2I.EventuallyPaid (fun a : Levels G => ∀ i, stow a 1 i ≤ (a.clock.hatBeta i)^(-(1/16):ℝ)) := by
  intro s P θ V
  obtain ⟨floor, _, hold, hfloor⟩ := collect_upper V.betaEntry _
    (fun j => eventually_transitions j _ _ (fun i _ => unit_stage (G:=G) (s.profile i)))
  refine ⟨{V with betaEntry := floor}, ⟨hold, le_rfl, le_rfl, le_rfl⟩, ?_⟩
  intro W hw B J a ha i
  have hi := hfloor (a.clock.J (i+1)) _ ((hw.beta _).trans (ha.pays i)) _ (step_paid a i)
  unfold stow fn
  rw [params_eq ha,show (a.budget i).threshold=Instrument.plain.t (a.clock.hatBeta i) from
    (Deployment.clock_eqns a.clock i).2.2.2.2.2.2]
  exact hi

/-- Choose the funded October witnesses with the absolute unit-charge estimate
    at every scale, retaining the penalty and component recipe. -/
theorem funded {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b) :
    ∃ (R : Run G) (T : Campaign R) (_ : Campaign.Pillars R T),
      R.family.path.levels.clock.kernel.penalty = b ∧
      R2I.Funded (Daisy.Charity.RG12.garment10 G) R T ∧
      Integration.ActualRunNativeComponentRecipe.Attached R ∧
      ∀ i, stow R.family.path.levels 1 i ≤ (R.family.path.levels.clock.hatBeta i)^(-(1/16):ℝ) := by
  obtain ⟨R,T,W,penalty,purchased,attached,charges,_⟩ :=
    OctoberRecovery.select_wilson_run hG hb (unit_paid (G:=G))
  exact ⟨R,T,W,penalty,purchased,attached,charges⟩

end OctoberRecovery.Shooting

#print axioms OctoberRecovery.Shooting.unit_stage
#print axioms OctoberRecovery.Shooting.unit_paid
#print axioms OctoberRecovery.Shooting.funded
