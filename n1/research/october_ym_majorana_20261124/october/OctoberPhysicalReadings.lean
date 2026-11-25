-- SPDX-License-Identifier: Apache-2.0
import OctoberAnalyticReadings
import YM.UVExtension.Camp.Veto
import YM.UVExtension.Upland.Summit

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.FullVolume.Ray YM.UVExtension YM.UVExtension.Tabernacle
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open Filter Metric Set Function
open scoped Topology

private theorem raw_disk {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    [CompleteSpace Y] {F : ℕ → ℂ → Y} {f : ℂ → Y} {w : ℝ} (hw : 0 < w)
    (hN : ∀ N, AnalyticOnNhd ℂ (F N) (ball (0 : ℂ) 1))
    (hf : AnalyticOnNhd ℂ f (ball (0 : ℂ) 1))
    (limits : ∀ K : Set ℂ, K ⊆ ball (0 : ℂ) 1 → IsCompact K →
      TendstoUniformlyOn F f atTop K) :
    (∀ N, AnalyticOnNhd ℂ (fun z => F N (z / (w : ℂ))) (ball (0 : ℂ) w)) ∧
    Camp.SummitUV w (fun N z => F N (z / (w : ℂ))) := by
  let g := fun z : ℂ => z / (w : ℂ)
  have maps : MapsTo g (ball (0 : ℂ) w) (ball (0 : ℂ) 1) := by
    intro z hz
    apply mem_ball_zero_iff.mpr
    rw [show g z = z / (w : ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hw.le]
    exact (div_lt_one hw).2 (mem_ball_zero_iff.mp hz)
  have hol : AnalyticOnNhd ℂ g (ball (0 : ℂ) w) := fun _ _ => analyticAt_id.div_const
  have finite (N : ℕ) : AnalyticOnNhd ℂ (F N ∘ g) (ball (0 : ℂ) w) := (hN N).comp hol maps
  have loc := (tendstoLocallyUniformlyOn_iff_forall_isCompact (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))).2 limits
  refine ⟨finite, f ∘ g, hf.comp hol maps, fun j => ?_⟩
  induction j with
  | zero =>
    simpa only [iteratedDeriv_zero,Function.comp_def,g] using loc.comp g maps hol.continuousOn
  | succ j ih =>
    simp_rw [iteratedDeriv_succ]
    apply ih.deriv _ isOpen_ball
    filter_upwards with N
    intro x hx
    rw [iteratedDeriv_eq_iterate]
    exact ((finite N x hx).iterated_deriv j).differentiableAt.differentiableWithinAt

/-- In the additive physical offset from the level-zero inverse coupling,
    all derivatives of both readings converge locally uniformly throughout
    the campaign's open disk. The finite models equal the prescribed data on
    every real trial in that disk. -/
theorem physical_trial_readings {G : Gauge} {R : Run G} (T : Campaign R)
    (volume : Locrian R) (wild : Jams.Wild R.kit.shape R.alloy.delay) (m p : ℕ) :
    let I := Pass.stageP R.alloy.B.a m p
    let w := Muse.Contest.beamWidth R.alloy.B.a
    ∃ (B : ℕ → ℂ → ℂ) (A : ℕ → ℂ → Readings G I.p (R.family.side m p)),
      (∀ N (δ : ℝ) (Z : Muse.Contest N p T.L), m ≤ N → |δ| < w →
        Z.bonusB = R.alloy.B.a.clock.bar + δ →
        B N δ = (Z.trail m).beta ∧ A N δ =
          tuning I.p I.b I.k ((Z.trail m).activities.E,(Z.trail m).activities.K)) ∧
      (∀ N (δ : ℝ), |δ| < w → ∃ Z : Muse.Contest N p T.L,
        Z.bonusB = R.alloy.B.a.clock.bar + δ ∧
        ∀ Z' : Muse.Contest N p T.L, Z'.bonusB = R.alloy.B.a.clock.bar + δ →
          ∀ i, i ≤ N → Z.trail i = Z'.trail i) ∧
      (∀ N, AnalyticOnNhd ℂ (B N) (ball (0 : ℂ) w) ∧
        AnalyticOnNhd ℂ (A N) (ball (0 : ℂ) w)) ∧
      Camp.SummitUV w B ∧ Camp.SummitUV w A := by
  intro I w
  obtain ⟨B,b,A,a,actual,hb,ha,finite,derivatives⟩ := analytic_trial_readings T volume wild m p
  have hw : 0 < w := Muse.Contest.raise T.gains
  obtain ⟨fB,lB⟩ := raw_disk hw (fun N => (finite N).1) hb (fun K hK hC => by
    simpa only [iteratedDeriv_zero] using (derivatives 0 K hK hC).1)
  obtain ⟨fA,lA⟩ := raw_disk hw (fun N => (finite N).2) ha (fun K hK hC => by
    simpa only [iteratedDeriv_zero] using (derivatives 0 K hK hC).2)
  have parameter (δ : ℝ) (hδ : |δ| < w) : ∃ s : sun, s.val = δ / w ∧
      Muse.Contest.ask R.alloy.B.a s.val = R.alloy.B.a.clock.bar + δ := by
    have bound : |δ / w| ≤ 1 := by
      rw [abs_div,abs_of_pos hw]
      exact (div_le_one hw).2 hδ.le
    refine ⟨⟨δ / w,abs_le.mp bound⟩,rfl,?_⟩
    change R.alloy.B.a.clock.bar + (δ/w)*w = _
    rw [div_mul_cancel₀ _ hw.ne']
  refine ⟨fun N z => B N (z / (w : ℂ)),fun N z => A N (z / (w : ℂ)),?_,?_,
    fun N => ⟨fB N,fA N⟩,lB,lA⟩
  · intro N δ Z hm hδ hp
    obtain ⟨s,scaled,reaches⟩ := parameter δ hδ
    simpa only [scaled,Complex.ofReal_div] using actual N s Z hm (hp.trans reaches.symm)
  intro N δ hδ
  obtain ⟨s,_,reaches⟩ := parameter δ hδ
  have curves := Campaign.offers T volume wild
  obtain ⟨Z,hZ⟩ := curves.beta p N s
  exact ⟨Z,hZ.trans reaches,fun Z' hZ' => curves.unique p N Z Z' ((hZ.trans reaches).trans hZ'.symm)⟩

/-- At zero physical offset the finite analytic representatives equal the
    original Upland.Normal and the inverse coupling of this Run.family. -/
theorem actual_physical_readings {G : Gauge} {R : Run G} (T : Campaign R)
    (volume : Locrian R) (wild : Jams.Wild R.kit.shape R.alloy.delay) (m p : ℕ) :
    let w := Muse.Contest.beamWidth R.alloy.B.a
    ∃ (B : ℕ → ℂ → ℂ)
      (A : ℕ → ℂ → Readings G (R.family.path.levels.budget m) (R.family.side m p)),
      (∀ N, m ≤ N → B N 0 = R.family.path.β N p m ∧ A N 0 = Upland.Normal R.family m p N) ∧
      (∀ N, AnalyticOnNhd ℂ (B N) (ball (0 : ℂ) w) ∧
        AnalyticOnNhd ℂ (A N) (ball (0 : ℂ) w)) ∧
      Camp.SummitUV w B ∧ Camp.SummitUV w A ∧
      ∀ d, Arrives (fun N => iteratedDeriv d (B N) 0) ∧
        Arrives (fun N => iteratedDeriv d (A N) 0) := by
  intro w
  obtain ⟨B,A,actual,_,finite,limitsB,limitsA⟩ := physical_trial_readings T volume wild m p
  have hw : 0 < w := Muse.Contest.raise T.gains
  refine ⟨B,A,fun N hm => ?_,finite,limitsB,limitsA,fun d => ?_⟩
  · have accepted : (T.center N p).bonusB = R.alloy.B.a.clock.bar + 0 := by
      rw [add_zero]
      exact R.makes.wilson.reaches N p
    exact actual N 0 (T.center N p) hm (by simpa only [abs_zero] using hw) accepted
  obtain ⟨b,_,hb⟩ := limitsB
  obtain ⟨a,_,ha⟩ := limitsA
  exact ⟨⟨_,(hb d).tendsto_at (mem_ball_self hw)⟩,⟨_,(ha d).tendsto_at (mem_ball_self hw)⟩⟩

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.physical_trial_readings
#print axioms OctoberRecovery.Sharp.actual_physical_readings
