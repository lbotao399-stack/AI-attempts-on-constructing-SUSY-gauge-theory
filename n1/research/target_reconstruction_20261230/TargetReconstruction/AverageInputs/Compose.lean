import TargetReconstruction.AverageInputs.Nodes

/-! # Interaction from the average: the composition -/

namespace TargetReconstruction.Average
open Complex MeasureTheory Filter Paper
open scoped Topology ComplexConjugate

/-- The bilinear and the seven correlations of the four fields converge in almost every sector along subsequences, and this is all that the two conclusions need. -/
theorem interactionFromAverage_of (hS : SettleNode) (hL : LogarithmNode) (hD : DefectNode) : InteractionFromAverage := by
  intro V _ _ o G j T hT hc h S _ P F dec
  obtain ⟨r, f, g, f', g', c, r0, hr, hs, hf, hg, hf', hg', c0, st⟩ := h.bilinear
  obtain ⟨v, u, a, b, hv, hu, sa, sb, ne⟩ := h.wick
  obtain ⟨φ, hφ, h1⟩ := hS V o G T hT hc S P F dec Unit (fun _ n => _) (fun _ => c) fun _ => st
  obtain ⟨ψ, -, h2⟩ := hS V o G T hT hc S P F dec (Option {p : Fin 4 × Fin 4 // p.1 < p.2})
    (fun q n => q.elim (List.ofFn fun i => (j (v n i), u n i)) fun p => [(j (v n p.1.1), u n p.1.1), (j (v n p.1.2), u n p.1.2)]) (fun q => q.elim a fun p => b p.1.1 p.1.2) fun q => by
      cases q with
      | none => exact sa
      | some p => exact sb _ _ p.2
  filter_upwards [h1, h2] with s k1 k2
  exact ⟨hL V o (F s) (dec.wightman s) (dec.regular s) j (r ∘ φ) f g (f' ∘ φ) (g' ∘ φ) c (fun n => r0 _) (hr.comp hφ.tendsto_atTop) hs hf hg (fun n => hf' _) (fun n => hg' _) c0 (k1 ()),
    hD V o (F s) (dec.wightman s) (dec.regular s) j (v ∘ ψ) (u ∘ ψ) a b (fun n => hv _) (fun n => hu _) (k2 none) (fun i k ik => k2 (some ⟨(i, k), ik⟩)) ne⟩

end TargetReconstruction.Average
