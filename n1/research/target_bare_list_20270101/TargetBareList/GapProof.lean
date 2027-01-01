import TargetBareList.Proof
import TargetBareList.Gap

/-!
# The mass gap beside the list with one bare presentation

Proofs of `GapAsksNoMore` and `GapFromBareList`. A repackaging of `GapAverage.superYangMillsWithGap_of_one`.
-/

noncomputable section
namespace TargetBareList
open Filter Paper TargetReconstruction
open scoped Topology

/-- The clauses of the gap pass from the one presentation to every presentation. -/
theorem gapArray {K : References} {c p N β e} (a : Presented K c p N β e) (b : OneArray c p N β e)
    (z : b.Z = a.Z) (m : b.mix = a.mix) (g : a.Gap) : b.Gap := by
  obtain ⟨Z, mix, ref, h1, h2, h3, h4, h5, h6, h7, h8⟩ := b
  dsimp only at z m; subst z m
  intro X ι hX φ ψ S W hφ hψ hS hW
  obtain ⟨ℓ, t, ht, hℓ, f⟩ := g φ ψ _ _ hφ hψ (TargetBareTransport.cutoff a.bare hX hS) (TargetBareTransport.period a.bare hX hW)
  exact ⟨ℓ, t, ht, hℓ, fun l => by obtain ⟨Y, y⟩ := f l; exact ⟨TargetBareTransport.limitData a.bare hX Y, y⟩⟩

/-- With the clauses of the gap the new list asks no more than `OneInputs`. -/
theorem gapAsksNoMore : GapAsksNoMore := by
  intro K I
  refine ⟨⟨I.P, I.even, I.estimates, ?_⟩, rfl⟩
  intro c q hc hq
  obtain ⟨z, hz, h⟩ := I.arrays c q hc hq
  refine ⟨z, hz, h.mono fun δ h s hs H r B hH hB => ?_⟩
  obtain ⟨t, v, ht, hv, e, he, a, ⟨ha, hg⟩, hK⟩ := h s hs H r B hH hB
  obtain ⟨X, ι, hX⟩ := TargetBareTransport.presentation a.blocks a.antisymmetric a.turns
  have f := (TargetBareTransport.fixed (ref := a.ref) hX I.P.cutoff (fun m => I.P.period _)).mp ⟨a, ha, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, pr, b, s', co, ma, en⟩ := f
  exact ⟨t, v, ht, hv, e, he,
    { Z := a.Z, mix := a.mix, ref := a.ref, blocks := a.blocks, antisymmetric := a.antisymmetric, turns := a.turns,
      equivariant := a.equivariant, allowed := hK, X := X, ι := ι, bare := hX, probes := probes_of_marked hX I.P.cutoff s',
      bound := b, products := pr, comparison := co, many := ma, energy := en }, hg X ι hX⟩

/-- **The mass gap from the new list and the clauses of the gap.** Conditional: none of these clauses is proved. -/
theorem gapRoot : GapFromBareList := by
  rintro K ⟨J⟩
  refine GapAverage.superYangMillsWithGap_of_one ⟨⟨J.P, J.even, J.estimates, ?_⟩⟩
  intro c q hc hq
  obtain ⟨z, hz, h⟩ := J.arrays c q hc hq
  refine ⟨z, hz, h.mono fun δ h s hs H r B hH hB => ?_⟩
  obtain ⟨t, v, ht, hv, e, he, a, g⟩ := h s hs H r B hH hB
  obtain ⟨b, hb, z, m, _⟩ := array a J.P.cutoff
  exact ⟨t, v, ht, hv, e, he, b, hb, gapArray a b z m g⟩

end TargetBareList
