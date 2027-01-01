import LatticeDag.Split.Ring.Frame

/-! Closed vectors in any one bounded set have uniformly vanishing free response. The vectors may depend on the level. -/

noncomputable section

open Filter Topology Set Function
open Complex GoT GoT.Theory LatticeDag.RingSplit
namespace ChiralAlignment

variable {T : Theory} {M : Free} {F : Frame M T} {N : ℕ}

theorem bounded (f : F.Free3) (α : Fin 2) (L : M.X (N+1) →ₗ[ℂ] ℂ)
    (C : ℝ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ V : T.dim N, T.δb α V = 0 → ‖F.J N i V‖ ≤ C →
      ‖L (M.δb N α (F.J N i V))‖ < ε := by
  by_contra no
  have bad : ∃ᶠ i in atTop, ∃ V : T.dim N, T.δb α V = 0 ∧ ‖F.J N i V‖ ≤ C ∧
      ε ≤ ‖L (M.δb N α (F.J N i V))‖ := by
    unfold Filter.Frequently
    simpa only [not_exists,not_and,not_le] using no
  obtain ⟨σ,up,h⟩ := extraction_of_frequently_atTop bad
  choose V z b n using h
  obtain ⟨v,_,τ,u,lim⟩ := (isCompact_closedBall (0 : M.X N) C).tendsto_subseq
    (x := fun i => F.J N (σ i) (V i)) (fun i => by simpa [Metric.mem_closedBall] using b i)
  have t : F.To N (σ ∘ τ) (fun i => (V (τ i) : T.L)) v := ⟨V ∘ τ,fun _ => rfl,lim⟩
  have e : M.δb N α v = 0 := Frame.closed_lim f (up.comp u).tendsto_atTop t (fun i => z _)
  have l := (L.continuous_of_finiteDimensional.continuousAt.tendsto.comp
    ((M.δb N α).continuous_of_finiteDimensional.continuousAt.tendsto.comp lim)).norm
  have a : ε ≤ ‖L (M.δb N α v)‖ := ge_of_tendsto l (Eventually.of_forall fun i => n (τ i))
  rw [e,map_zero,norm_zero] at a
  exact (not_le_of_gt p) a

end ChiralAlignment

#print axioms ChiralAlignment.bounded
