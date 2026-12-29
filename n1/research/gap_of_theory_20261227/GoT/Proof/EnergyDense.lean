import GoT.Compat
import GoT.Lib.Energy
import GoT.Stmt.SymbolBound
import GoT.Stmt.EnergyDense

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace GoT.FourierTransform
open Complex Matrix Filter Topology MeasureTheory

open GoT GoT.Energy GoT.PoincareRep GoT.Band in
theorem GoT.Proof.EnergyDense : GoT.Stmt.SymbolBound → GoT.Stmt.EnergyDense := by
  intro bound H _ _ _ U sp
  have pos (v : U.smooth) : 0 ≤ (⟪(v : H), (U.P 0 v : H)⟫_ℂ).re := by
    have := lower U bound sp le_rfl v 0 (by simp [smear_apply])
      (fun p => ⟨0, le_rfl, zero_le_one, by simp [symbol]⟩)
      (fun p hp h => absurd hp.1 (not_le.mpr h))
    simpa using this
  refine ⟨P_symm U, pos, fun E hE v hv => ?_, fun v k s hs => ?_⟩
  · rcases hE.eq_or_lt with rfl | hE
    · simpa using pos v
    have l : ∀ a ∈ Set.Ico 0 E, a * ‖(v : H)‖ ^ 2 ≤ (⟪(v : H), (U.P 0 v : H)⟫_ℂ).re := by
      intro a ha
      obtain ⟨g, -, gs, g1, gr⟩ := exists_low_cutoff ha.2
      refine lower U bound sp ha.1 v g ?_ gr fun p hp h =>
        (eventually_nhdsSet_iff_forall.mp g1 p ⟨hp, h.le⟩).self_of_nhds
      have r : ∀ p, ∃ r : ℝ, symbol g p = r := fun p => (gr p).imp fun _ h => h.2.2
      rw [← inner_self_eq_zero (𝕜 := ℂ), ← smear_symm U g r]
      exact hv _ (smear_mem_low_of U g gs _)
    have c : Tendsto (fun a : ℝ => a * ‖(v : H)‖ ^ 2) (𝓝[<] E) (𝓝 (E * ‖(v : H)‖ ^ 2)) :=
      ((continuous_id.mul continuous_const).tendsto E).mono_left nhdsWithin_le_nhds
    exact le_of_tendsto c (by
      filter_upwards [Ico_mem_nhdsLT hE] with a ha using l a ha)
  · have t := cut_tendsto U bound sp (U.energy k v : H)
    obtain ⟨n, hn⟩ := (Metric.tendsto_atTop.mp t s hs).imp fun n h => h n le_rfl
    refine ⟨n + 1, by positivity, act U (cut n) v, cut_low U n v, ?_⟩
    rw [map_sub, energy_act]
    rw [dist_comm, dist_eq_norm] at hn
    exact hn
