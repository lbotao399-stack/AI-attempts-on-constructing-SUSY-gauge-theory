-- SPDX-License-Identifier: Apache-2.0
import OctoberReadingLinear
import YM.FullVolume.Glide.Vac

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.FullVolume YM.FullVolume.Ray YM.FullVolume.Amp
open YM.FullVolume.Urns YM.UVExtension YM.UVExtension.Tabernacle
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open Filter Metric Set
open scoped Topology

/-- Strong holomorphic continuation of the normalized activity readings and
    the coupling for the same finite trajectories. The unit disk is the
    source's parameter in Contest.ask. Every order of coupling derivative
    converges uniformly on every compact subset of that disk. -/
theorem analytic_trial_readings {G : Gauge} {R : Run G} (T : Campaign R)
    (volume : Locrian R) (wild : Jams.Wild R.kit.shape R.alloy.delay) (m p : ℕ) :
    let I := Pass.stageP R.alloy.B.a m p
    let E := Readings G I.p (R.family.side m p)
    ∃ (bN : ℕ → ℂ → ℂ) (b : ℂ → ℂ) (aN : ℕ → ℂ → E) (a : ℂ → E),
      (∀ N (s : sun) (Z : Muse.Contest N p T.L), m ≤ N →
        Z.bonusB = Muse.Contest.ask R.alloy.B.a s.val →
        bN N (s.val : ℂ) = (Z.trail m).beta ∧
        aN N (s.val : ℂ) = tuning I.p I.b I.k
          ((Z.trail m).activities.E,(Z.trail m).activities.K)) ∧
      AnalyticOnNhd ℂ b (ball (0 : ℂ) 1) ∧ AnalyticOnNhd ℂ a (ball (0 : ℂ) 1) ∧
      (∀ N, AnalyticOnNhd ℂ (bN N) (ball (0 : ℂ) 1) ∧
        AnalyticOnNhd ℂ (aN N) (ball (0 : ℂ) 1)) ∧
      ∀ (d : ℕ) (K : Set ℂ), K ⊆ ball (0 : ℂ) 1 → IsCompact K →
        TendstoUniformlyOn (fun N => iteratedDeriv d (bN N)) (iteratedDeriv d b) atTop K ∧
        TendstoUniformlyOn (fun N => iteratedDeriv d (aN N)) (iteratedDeriv d a) atTop K := by
  intro I E
  let L := completedReadings I
  obtain ⟨B,A,B₀,A₀,hB,hA,βc,ac,finite⟩ := T.sprang p volume wild m
  have curves := Campaign.offers T volume wild
  refine ⟨fun N => shine Complex.ofRealCLM (B N), shine Complex.ofRealCLM B₀,
    fun N => shine L (A N), shine L A₀, ?_,
    fun z hz => Amp.hol _ _ z (mem_ball_zero_iff.mp hz),
    fun z hz => Amp.hol _ _ z (mem_ball_zero_iff.mp hz),
    fun N => ⟨fun z hz => Amp.hol _ _ z (mem_ball_zero_iff.mp hz),
      fun z hz => Amp.hol _ _ z (mem_ball_zero_iff.mp hz)⟩, ?_⟩
  · intro N s Z hm hz
    obtain ⟨hβ,ha⟩ := (finite N).2.2 hm s Z hz
    obtain ⟨_,f,hf,chart⟩ := curves.alignment p N Z m hm
    constructor
    · exact (Amp.opening Complex.ofRealCLM (B N) s).trans (congrArg Complex.ofReal hβ.symm)
    · calc
        _ = L (Beam.read (Lark.Glide.cloud R.alloy.B.a m p) s (A N)) := Amp.opening L (A N) s
        _ = L (f : UniformSpace.Completion (Show I)) := congrArg _ (ha.symm.trans chart.symm)
        _ = tuning I.p I.b I.k (Show.peek f).val := completedReadings_coe f
        _ = _ := by rw [← hf]; rfl
  intro d K within compact
  exact ⟨(tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
    ((Amp.Beam.version Complex.ofRealCLM B₀ hB (fun N => (finite N).1) βc d).mono within),
    (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact compact).mp
    ((Amp.Beam.version L A₀ hA (fun N => (finite N).2.1) ac d).mono within)⟩

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.analytic_trial_readings
