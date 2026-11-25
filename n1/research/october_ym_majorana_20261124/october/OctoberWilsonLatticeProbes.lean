-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonLatticeBridge
import OctoberWilsonMovingPoints
import OctoberPublicWilsonExtraction

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.OPE.Orbits Filter MeasureTheory Metric
open scoped Topology

/-- Starting at the ordered smears of an extracted Wilson table, measure its
    quotient fields at moving configurations by signed-error-controlled finite
    lattice expectations of positive smooth probes. -/
theorem projected_lattice_probes {g : GaugeGroup} {C : Family g.core}
    {p : Extraction.Order} {S : Table C.book} (F : Final C p S)
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    {s : Extraction.Sequence} (ordered : (Extraction.Order.mk .full s).Ordered C S)
    (n : ℕ → ℕ) (v : ∀ j, Fin (n j) → C.book.Token)
    (x : ∀ j, YangMills.Points (n j)) (sep : ∀ j, x j ∈ WilsonFamily.separated (n j))
    (r ε : ℕ → ℝ) (rad : ∀ j, 0 < r j) (err : ∀ j, 0 < ε j)
    (smooth : ∀ j, ContinuousOn ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v j))
      (WilsonFamily.separated (n j))) :
    ∃ (t : ∀ j, WilsonFamily.SeparatedTest (n j)) (q : ℕ → ℕ), StrictMono q ∧
      (∀ j, tsupport (t j) ⊆ ball (x j) (r j) ∧ (∀ y, 0 ≤ (t j y).re ∧ (t j y).im = 0) ∧
        (∫ y, t j y) = 1) ∧
      ∀ j k, q j ≤ k → ∃ N : ℕ, ∀ m ≥ N,
        dist ((wilsonFamily C).smear m (s k) (v j) (t j))
          ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v j) (x j)) < ε j :=
    public_wilson_moving_points (wilsonFamily C) (projected_wilson_limit C F Q ordered)
      n v x sep smooth r ε rad err

/-- For a public October hierarchy, reconstruction supplies all the needed
    continuity and every field has a lattice representative. -/
theorem physical_lattice_probes {g : GaugeGroup} {C : WilsonFamily g}
    {p : ℕ → ℕ} {T : Hierarchy C} (props : T.Properties p)
    (n : ℕ → ℕ) (fields : ∀ j, Fin (n j) → T.Tag)
    (x : ∀ j, YangMills.Points (n j)) (sep : ∀ j, x j ∈ WilsonFamily.separated (n j))
    (r ε : ℕ → ℝ) (rad : ∀ j, 0 < r j) (err : ∀ j, 0 < ε j) :
    ∃ (v : ∀ j, Fin (n j) → C.Token) (t : ∀ j, WilsonFamily.SeparatedTest (n j)) (q : ℕ → ℕ),
      (∀ j, T.project ∘ v j = fields j) ∧ StrictMono q ∧
      (∀ j, tsupport (t j) ⊆ ball (x j) (r j) ∧ (∀ y, 0 ≤ (t j y).re ∧ (t j y).im = 0) ∧
        (∫ y, t j y) = 1) ∧
      ∀ j k, q j ≤ k → ∃ N : ℕ, ∀ m ≥ N,
        dist (C.smear m (p k) (v j) (t j)) (T.correlation none (fields j) (x j)) < ε j := by
  choose v represents using fun j i => props.reconstruction.represents (fields j i)
  have eqn (j : ℕ) : T.project ∘ v j = fields j := funext (represents j)
  obtain ⟨t,q,strict,bump,near⟩ := public_wilson_moving_points C props.wilson n v x sep
    (fun j => (props.reconstruction.smooth none _).continuousOn) r ε rad err
  exact ⟨v,t,q,eqn,strict,bump,fun j k hk => eqn j ▸ near j k hk⟩

end OctoberRecovery
#print axioms OctoberRecovery.projected_lattice_probes
#print axioms OctoberRecovery.physical_lattice_probes
