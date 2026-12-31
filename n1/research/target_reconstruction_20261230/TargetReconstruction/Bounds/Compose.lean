import TargetReconstruction.Bounds.Nodes

/-! # `LimitsFromBounds` from the nodes -/

namespace TargetReconstruction.Bounds
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology SchwartzMap ComplexConjugate
noncomputable section

variable {R : Type}

theorem word_get (w : Word R) : word (fun j => (w.get j).1) (fun j => (w.get j).2) = w := List.ofFn_get w

theorem onTorus_of_separate {d : ℝ} {w : Word R} (h : Separate d w) : OnTorus d w.length fun j => tsupport (w.get j).2 := by
  obtain ⟨ε, hε, hc, hs⟩ := h
  exact ⟨fun j => hc _ (w.get_mem j), ε, hε, fun i j hij => List.pairwise_iff_get.1 hs i j hij⟩

theorem inSpace_of_disjoined {w : Word R} (h : Disjoined w) : InSpace w.length fun j => tsupport (w.get j).2 :=
  ⟨fun j => h.1 _ (w.get_mem j), fun i j hij => List.pairwise_iff_get.1 h.2 i j hij⟩

theorem separate_word {d : ℝ} {k : ℕ} {K : Fin k → Set Space} (h : OnTorus d k K) (v : Fin k → R) {g : Fin k → Test} (hg : Fits K g) : Separate d (word v g) := by
  obtain ⟨hc, ε, hε, hs⟩ := h
  refine ⟨ε, hε, fun e he => ?_, List.pairwise_ofFn.2 fun i j hij x hx y hy => hs i j hij x (hg i hx) y (hg j hy)⟩
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 he
  exact (hc j).of_isClosed_subset (isClosed_tsupport _) (hg j)

theorem disjoined_word {k : ℕ} {K : Fin k → Set Space} (h : InSpace k K) (v : Fin k → R) {g : Fin k → Test} (hg : Fits K g) : Disjoined (word v g) := by
  refine ⟨fun e he => ?_, List.pairwise_ofFn.2 fun i j hij => (h.2 i j hij).mono (hg i) (hg j)⟩
  obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 he
  exact (h.1 j).of_isClosed_subset (isClosed_tsupport _) (hg j)

theorem limitsFromBounds_of (diagonal : DiagonalNode) (support : SupportNode) (array : ArrayNode) (enlarge : EnlargeNode) (laws : LawsNode) (wall : WallNode)
    (split : Periodic.SplitNode) (cell : Periodic.CellNode) (words : Periodic.WordNode) : LimitsFromBounds := by
  intro c p N β Z X hc hp hN hp' hcells hB hL
  obtain ⟨φ, S, hφ, h⟩ := diagonal ℕ X.R (X.value c β) (fun m => OnTorus (p m)) X.countable (fun m => support.1 _ (hp m)) (fun _ _ _ h => h.1)
    (fun m k K _ => .of_forall fun n => array c p N β Z X hc hp m n k K) fun m k K hK v g hg => hB m _ (separate_word hK v hg)
  have hS : X.CutoffLimit c β φ S := fun m w hw => by
    simpa only [word_get] using (h m _ _ (onTorus_of_separate hw)).2 (fun j => (w.get j).1) (fun j => (w.get j).2) fun j => subset_rfl
  have hX := hL φ S hφ hS
  obtain ⟨V, _, _, o, ev, cov⟩ := enlarge p N Z X
  have hP := laws c p N β Z X φ S hc hp hN hp' hcells hφ hS hX V o ev cov
  obtain ⟨ℓ, hℓ, hcell⟩ := hcells
  have hb : ∀ w, Disjoined w → ∃ B : ℝ, ∀ᶠ m in atTop, ‖S m w‖ ≤ B := fun w hw => by
    choose r hr using cov.onto
    have e : (w.map fun e => (r e.1, e.2)).map (fun e => (ev e.1, e.2)) = w := by simp [List.map_map, Function.comp_def, hr]
    have hw' : Disjoined (w.map fun e => (r e.1, e.2)) := ⟨fun e he => by obtain ⟨a, ha, rfl⟩ := List.mem_map.1 he; exact hw.1 a ha, List.pairwise_map.2 hw.2⟩
    simpa only [e] using wall split V o p _ hP ℓ hℓ (words cell V o p _ hP ℓ hℓ hcell) _ hw'
  obtain ⟨ψ, W, hψ, k⟩ := diagonal Unit X.R (fun _ => S) (fun _ => InSpace) X.countable (fun _ => support.2.1) (fun _ _ _ h => h.1)
    (fun _ k K hK => (hp'.eventually (support.2.2 k K hK)).mono fun m hm => (h m k K hm).1) fun _ k K hK v g hg => hb _ (disjoined_word hK v hg)
  exact ⟨φ, ψ, S, W (), hφ, hψ, hS, fun w hw => by
    simpa only [word_get] using (k () _ _ (inSpace_of_disjoined hw)).2 (fun j => (w.get j).1) (fun j => (w.get j).2) fun j => subset_rfl⟩

end
end TargetReconstruction.Bounds
