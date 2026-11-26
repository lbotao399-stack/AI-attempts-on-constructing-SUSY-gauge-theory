-- SPDX-License-Identifier: Apache-2.0
import OctoberCompactGaugeStep
import YM.Independent.ConstructionRun

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery.Shooting
open YM YM.PhysicalNext.Repeat YM.PhysicalNext.Repeat.Legato YM.RG YM.RG.Shoot
open YM.AnalyticBridge.VerifiedReset YM.UVNext.CouplingReset Filter Set
open Rain.OctoberRecovery
open scoped Topology

/-- Actual Wilson starters for arbitrary continuous bare couplings in the original band. -/
theorem funded_compact_starter {G : Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b)
    {ι : Type*} [TopologicalSpace ι] (N n : ℕ) (β : ι → ℝ) (hc : Continuous β) :
    let R := Independent.fundedRun g hb
    let B := R.alloy.B
    (∀ i, β i ∈ band B.a N) →
    ∃ Q : ι → RG.Rep G (B.a.S.side N n), Surface (B.a.budget N) Q ∧
      ∀ i, (Q i).beta = β i ∧ Lives B.bake N N n (Q i) ∧ B.bake.Starter N n (Q i) := by
  intro R B hin
  obtain ⟨T, H, hT⟩ := R.kit.originsHere N n
  have within (i : ι) : Tendsto β (𝓝 i) (𝓝[band B.a N] (β i)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.tendsto i, Eventually.of_forall hin⟩
  refine ⟨T ∘ β, ?_, fun i => hT (β i) (hin i)⟩
  refine ⟨continuous_iff_continuousAt.mpr (fun i => (H.beta _ (hin i)).tendsto.comp (within i)),
    continuous_iff_continuousAt.mpr (fun i => (H.v _ (hin i)).tendsto.comp (within i)),
    fun i j => H.reg _ (hin i) _ (hin j), fun i j => H.forced _ (hin i) _ (hin j), ?_⟩
  intro ε he i
  exact (within i).eventually (H.continuous ε he _ (hin i))

/-- The October funded run provides the supplier, including its numerical prices. -/
theorem funded_compact_step {G : Gauge} (g : G.Simple) {b : ℝ} (hb : 0 < b)
    {ι : Type*} [MetricSpace ι] [CompactSpace ι] [Nonempty ι] {N m n : ℕ} (hm : m < N) :
    let R := Independent.fundedRun g hb
    let B := R.alloy.B
    ∀ Q : ι → RG.Rep G (B.a.S.side (m+1) n), Surface (B.a.budget (m+1)) Q →
      (∀ i, Lives B.bake N (m+1) n (Q i) ∧ (Q i).beta ∈ band B.a (m+1)) →
      ∃ z : ι → RG.Rep G (B.a.S.side m n), Surface (B.a.budget m) z ∧
        ∀ i, B.Move N m n (z i) (Q i) ∧
          |(z i).beta - ((Q i).beta + B.kin.alpha N m)| ≤ width B.a m R.kit.post ∧
          (B.a.budget m).threshold^2 * |(z i).beta - ((Q i).beta + B.kin.alpha N m)| ≤
            Time.forecastE B.a m := by
  intro R B Q hQ hL
  exact compact_metric_step R.kit.pledging R.kit.inn R.kit.floor (fun j i _ => R.kit.settles j i)
    hm g hQ hL

end OctoberRecovery.Shooting
#print axioms OctoberRecovery.Shooting.funded_compact_starter
#print axioms OctoberRecovery.Shooting.funded_compact_step
