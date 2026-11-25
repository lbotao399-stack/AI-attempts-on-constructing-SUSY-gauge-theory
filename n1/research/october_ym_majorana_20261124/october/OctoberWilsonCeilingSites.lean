-- SPDX-License-Identifier: Apache-2.0
import OctoberWilsonRawSites

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YangMills YM YM.Spec YM.OPE.Orbits YM.FullVolume YM.Lattice YM.Extraction
open Filter Set Metric YMReview.Acceptance
open scoped Topology

/-- For one fixed word, take the full mesh limit at the coordinatewise ceiling
    address and then follow the volume order of its own physical table. -/
theorem projected_ceiling_sites {g : GaugeGroup} {hg : g.IsSimple} {C : Family g.core}
    {p : Extraction.Order} {S : Table C.book} (F : Final C p S)
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (accepted : Accepted hg F) (bounds : FixedBounds C) {n : ℕ} (v : Fin n → C.book.Token)
    (x : YM.Points n) (separated : x ∈ conf n) (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      dist ((wilsonFamily C).finiteMoment N (p.per k) v (wrap _ ∘ address (C.S.a N) x))
        ((hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v) x) < ε := by
  obtain ⟨f, _, _, row, outer, _⟩ := projected_raw_sites F Q accepted bounds v
  filter_upwards [p.per.cofinal.eventually (room C.S (isCompact_singleton (x:=x))),
    outer.uniform {x} (singleton_subset_iff.mpr separated) isCompact_singleton _ (half_pos positive)] with k inside near
  have noHit := (no_wrap_hit C.S (inside (mem_singleton x))).2 separated
  have mesh := row (p.per k) x noHit (fun N => address (C.S.a N) x) id tendsto_id
    (Extraction.chosen (S:=C.S) x)
  filter_upwards [Metric.tendsto_nhds.mp mesh _ (half_pos positive)] with N fine
  exact (dist_triangle _ (f (p.per k) x) _).trans_lt
    ((add_lt_add fine (near x (mem_singleton x))).trans_eq (add_halves ε))

/-- A weighted physical law can be measured with the same microscopic word at
    every separation. The volume and full mesh limits have their original order. -/
theorem weighted_ceiling_sites {g : GaugeGroup} {hg : g.IsSimple} {C : Family g.core}
    {p : Extraction.Order} {S : Table C.book} (F : Final C p S)
    (Q : Reader F.sector.derivatives F.sector.turns F.room.kernel.spin)
    (accepted : Accepted hg F) (bounds : FixedBounds C) {n : ℕ} (v : Fin n → C.book.Token)
    (x : ℝ → YM.Points n) (separated : ∀ r > 0, x r ∈ conf n) (a : ℝ → ℝ) (z : ℂ)
    (limit : Tendsto (fun r => a r • (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v) (x r))
      (𝓝[>] 0) (𝓝 z)) (ε : ℝ) (positive : 0 < ε) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      dist (a r • (wilsonFamily C).finiteMoment N (p.per k) v (wrap _ ∘ address (C.S.a N) (x r))) z < ε := by
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ)) (a:=0),
    Metric.tendsto_nhds.mp limit _ (half_pos positive)] with r hr continuum
  let δ := (ε/2)/(1+‖a r‖)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  filter_upwards [projected_ceiling_sites F Q accepted bounds v (x r) (separated r hr) δ hδ] with k close
  filter_upwards [close] with N fine
  apply (dist_triangle _ (a r • (hierarchy F Q).correlation none ((hierarchy F Q).project ∘ v) (x r)) _).trans_lt
  apply (add_lt_add_of_le_of_lt _ continuum).trans_eq (add_halves ε)
  rw [dist_eq_norm,← smul_sub,norm_smul,← dist_eq_norm]
  calc
    _ ≤ ‖a r‖ * δ := mul_le_mul_of_nonneg_left fine.le (norm_nonneg _)
    _ ≤ (1 + ‖a r‖) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
    _ = ε/2 := by dsimp only [δ]; field_simp

end OctoberRecovery
#print axioms OctoberRecovery.projected_ceiling_sites
#print axioms OctoberRecovery.weighted_ceiling_sites
