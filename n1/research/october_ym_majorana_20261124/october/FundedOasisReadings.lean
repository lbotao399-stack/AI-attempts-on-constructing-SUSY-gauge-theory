-- SPDX-License-Identifier: Apache-2.0
import OctoberTrialReadings
import OctoberPhysicalReadings
import FundedMargins
import YM.UVExtension.Upland.Summit

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace OctoberRecovery.Sharp
open YM YM.RG YM.Lattice YM.Wilson YM.FullVolume YM.FullVolume.Urns
open YM.UVExtension YM.UVExtension.Tabernacle YM.AnalyticBridge.VerifiedReset
open YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato
open YM.PhysicalNext.Repeat.Daisy.Charity.RG12
open MeasureTheory Filter UniformSpace
open scoped Topology ContDiff Matrix.Norms.Frobenius

/-- Full-sequence norm convergence in the original published E/K readings
    and convergence of the actual inverse coupling on this very campaign. -/
theorem funded_winding {G : Gauge} (hG : G.Simple) {R : Run G} {T : Campaign R}
    {Δ : Decal G} (W : Campaign.Pillars R T) (paid : R2I.Funded Δ R T) (m p : ℕ) :
    Arrives (Upland.Normal R.family m p) ∧ Arrives (fun N => R.family.path.β N p m) := by
  have jewel := paid.jewel W hG
  apply winter_trial_readings jewel.curves m p (fun N => T.center N p) R.alloy.B.a.clock.bar
  have he (N : ℕ) : (T.center N p).bonusB = R.alloy.B.a.clock.bar :=
    jewel.actual.wilson.reaches N p
  simp only [he]
  exact tendsto_const_nhds

/-- The three observable conclusions of Oasis.oasis on the funded family.
    The fixed-period smear statement holds for every period and every finite word. -/
theorem funded_oasis_observables {G : Gauge} (hG : G.Simple) {R : Run G} {T : Campaign R}
    {Δ : Decal G} (W : Campaign.Pillars R T) (paid : R2I.Funded Δ R T) :
    (∀ N p, (∫ U, (R.family.path.rep N p 0).eval U ∂prior G (R.family.side 0 p)) =
      partition G (R.family.side N p) (R.family.beta N p)) ∧
    (∀ m p, Arrives (Upland.Normal R.family m p) ∧ Arrives (fun N => R.family.path.β N p m)) ∧
    ∀ p k (v : Fin k → R.family.book.Token) (t : Test k), Extraction.suitable R.family.S p t →
      Arrives (fun N => Extraction.Order.smears R.family N p v t) := by
  refine ⟨fun N p => R.family.path.partition_eq R.makes.wilson N p 0 (Nat.zero_le _),
    funded_winding hG W paid, ?_⟩
  intro p k v t ht
  obtain ⟨f,hf⟩ := funded_margins hG W paid p k v
  exact ⟨_,((hf 0).tests t ht).2⟩

/-- Every physical coupling derivative of the funded campaign converges in
    the same original reading space at zero offset and locally throughout
    the purchased open disk. -/
theorem funded_reference_derivatives {G : Gauge} {R : Run G} {T : Campaign R}
    {Δ : Decal G} (paid : R2I.Funded Δ R T) (m p : ℕ) :
    let w := Muse.Contest.beamWidth R.alloy.B.a
    ∃ (B : ℕ → ℂ → ℂ)
      (A : ℕ → ℂ → Readings G (R.family.path.levels.budget m) (R.family.side m p)),
      (∀ N, m ≤ N → B N 0 = R.family.path.β N p m ∧ A N 0 = Upland.Normal R.family m p N) ∧
      (∀ N, AnalyticOnNhd ℂ (B N) (Metric.ball (0 : ℂ) w) ∧
        AnalyticOnNhd ℂ (A N) (Metric.ball (0 : ℂ) w)) ∧
      Camp.SummitUV w B ∧ Camp.SummitUV w A ∧
      ∀ d, Arrives (fun N => iteratedDeriv d (B N) 0) ∧
        Arrives (fun N => iteratedDeriv d (A N) 0) :=
  actual_physical_readings T paid.locrian paid.wild m p

end OctoberRecovery.Sharp

#print axioms OctoberRecovery.Sharp.funded_winding
#print axioms OctoberRecovery.Sharp.funded_oasis_observables
#print axioms OctoberRecovery.Sharp.funded_reference_derivatives
