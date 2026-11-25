-- SPDX-License-Identifier: Apache-2.0
-- The five theorem statements retain the October submission's signatures.
import OctoberConstruction
import YM.Pert.Asymptotics.RawAxis

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace OctoberRecovery
open YM YM.Spec YM.Independent YM.Nonperturbative YM.OPE YM.OPE.Orbits
open YM.Contacts YM.Contacts.Solstice Filter MeasureTheory
open scoped Topology BigOperators

universe u v

theorem continuum_with_position_tests {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b) :
    let R := fundedRun hG hb
    R.family.path.levels.clock.kernel.penalty = b ∧
    ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table R.family.book)
      (F : Final R.family (p.refine q) S) (L : EveryPhase.Almanac F)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
      (M : Contacts.Devices F.sector.derivatives),
      (Extraction.Order.mk Extraction.Sequence.full (p.refine q).per).Ordered R.family S ∧
      FullVolume.PositionsUV R.family Extraction.Sequence.full ∧ Core.{u,v} hG F L Q ∧
      OPE.Nesting.Uniform F Q ∧ M.basis = Q.port ∧ MultipleLight F M ∧
      Nonempty (Contacts.Transport.SystemBasis M) ∧ Nonempty (Thresholds M) ∧
      ∃ X : Climb.Scaling S, Pert.FirstExtension F X ∧ Pert.Position.FourMeters F X := by
  obtain ⟨T, W, penalty, paid, _⟩ := (source_run_selection hG hb).choose_spec
  refine ⟨penalty, fun p => ?_⟩
  obtain ⟨q, _, S, F, L, Q, M, X, _, _, _, ordered, uv, _, core, _, _, nesting, _,
    same, contacts, basis, thresholds, first, four⟩ := analytic_at_order.{u,v} hG W paid p
  exact ⟨q, S, F, L, Q, M, ordered, uv, core,
    ⟨nesting.direct, nesting.tested, nesting.joint, nesting.jointLaw⟩,
    same, contacts, basis, thresholds, X, first, four⟩

theorem continuum {G : Gauge} (hG : G.Simple) {b : ℝ} (hb : 0 < b) :
    let R := fundedRun hG hb
    R.family.path.levels.clock.kernel.penalty = b ∧
    ∀ p : Extraction.Order, ∃ (q : Extraction.Order) (S : Table R.family.book)
      (F : Final R.family (p.refine q) S) (L : EveryPhase.Almanac F)
      (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
      (M : Contacts.Devices F.sector.derivatives),
      (Extraction.Order.mk Extraction.Sequence.full (p.refine q).per).Ordered R.family S ∧
      FullVolume.PositionsUV R.family Extraction.Sequence.full ∧ Core.{u,v} hG F L Q ∧
      OPE.Nesting.Uniform F Q ∧ M.basis = Q.port ∧ MultipleLight F M ∧
      Nonempty (Contacts.Transport.SystemBasis M) ∧ Nonempty (Thresholds M) := by
  obtain ⟨penalty, orders⟩ := continuum_with_position_tests.{u,v} hG hb
  refine ⟨penalty, fun p => ?_⟩
  obtain ⟨q, S, F, L, Q, M, ordered, uv, core, nested, same, contacts, basis, thresholds, _⟩ := orders p
  exact ⟨q, S, F, L, Q, M, ordered, uv, core, nested, same, contacts, basis, thresholds⟩

theorem celestial (G:Gauge) (h:G.Simple) : ∃ (C:Family G)(F: Extraction.Order)(S:Table C.book)(Z: Spec.Final C F S) (M:Devices Z.sector.derivatives), MultipleLight Z M ∧ Nonempty (Transport.SystemBasis M) ∧ Nonempty (Thresholds M) := by
  obtain ⟨_, orders⟩ := continuum.{0,0} h (b := 1) zero_lt_one
  obtain ⟨q, S, Z, L, Q, M, _, _, _, _, _, contacts, basis, thresholds⟩ := orders .full
  exact ⟨_, _, S, Z, M, contacts, basis, thresholds⟩

section
variable {G : Gauge} {C : Family G} {f : Extraction.Order} {S : Table C.book}

theorem core_point {hG : G.Simple} {F : Spec.Final C f S} {L : EveryPhase.Almanac F}
    {Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin}
    (H : Core.{u,v} hG F L Q)
    {I J : Type} [Fintype I] [Fintype J] {d : I → ℕ} {e : J → ℕ}
    (a : Labels S d) (b : Labels S e) {M η c ε : ℝ}
    (hM : 0 ≤ M) (hη : 0 < η) (hc : 0 < c) (hε : 0 < ε) (D : ℕ) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ (x : I → E4) (o : E4) (y : J → E4),
      WithinRoom r M η x o → ClearOf o y c → ∀ s : Viewers F,
      ‖whole (spectator F s) x a y b -
        ∑ j : Fin (D + 1), ∑ i : Q.channels j.val, Q.coef j.val i x a o *
          whole (spectator F s) (sole o) (sole (Q.actor j.val i) : Labels S (fun _ : Unit => j.val)) y b‖
        ≤ r ^ ((D : ℝ) + 1 - weight d - ε) := by
  filter_upwards [quantitative_separated F Q H.services a b hM hη hε D hc] with r bound
  intro x o y inside apart viewer
  exact (bound x o y inside apart).2.2.2 viewer

end

open YM.Pert.Asymptotics
variable {G : Gauge} {C : Family G} {N k : ℕ → ℕ} (hc : C.Makes) (hg : G.Simple)
include hc hg

theorem regulator_comparison (hi : ∀ᶠ i : ℕ in atTop, i≤N i) : Tendsto (fun i => regulatorRun C (N i) (k i) i * Real.sqrt (Real.log ((C.S.a i)⁻¹))) atTop (𝓝 ((Real.sqrt (2*b0 G))⁻¹)) := by
  let s := C.S.scale
  let a := fun i => C.path.β (N i) (k i) i
  have positive := C.S.divergent.eventually_gt_atTop 0
  have error : Tendsto (fun i => (a i - C.path.levels.clock.hatBeta i) / s i) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hc.wilson.running (ε/2) (half_pos hε), hi, positive] with i step inside hs
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hs]
    exact ((div_le_iff₀ hs).2 (step _ _ inside)).trans_lt (by linarith)
  have ratio := (error.add ((tendsto_const_nhds (x := C.path.levels.clock.bar)).div_atTop
    C.S.divergent)).add_const G.slopeConstant
  rw [zero_add, zero_add] at ratio
  have beta : Tendsto (fun i => a i / s i) atTop (𝓝 G.slopeConstant) := ratio.congr' (by
    filter_upwards [positive] with i hs
    change (a i - (C.path.levels.clock.bar + G.slopeConstant * s i)) / s i +
      C.path.levels.clock.bar / s i + G.slopeConstant = a i / s i
    field_simp [(show s i ≠ 0 from hs.ne')]
    ring)
  rw [← b0_normalizes] at beta
  have nonzero : Real.sqrt (2*b0 G) ≠ 0 := Real.sqrt_ne_zero'.2 (b0_normalizes (G := G) ▸ G.slopeConstant_pos hg)
  apply ((Real.continuous_sqrt.continuousAt.tendsto.comp beta).inv₀ nonzero).congr'
  filter_upwards [positive] with i hs
  change (Real.sqrt (a i / s i))⁻¹ = (Real.sqrt (a i))⁻¹ * Real.sqrt (s i)
  rw [Real.sqrt_div' _ hs.le, inv_div, div_eq_mul_inv, mul_comm]

end OctoberRecovery

#print axioms OctoberRecovery.continuum_with_position_tests
#print axioms OctoberRecovery.continuum
#print axioms OctoberRecovery.celestial
#print axioms OctoberRecovery.core_point
#print axioms OctoberRecovery.regulator_comparison
