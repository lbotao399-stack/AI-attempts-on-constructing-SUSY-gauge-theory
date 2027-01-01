import TargetBareList.Statements
import TargetReconstruction.OneInputs

/-!
# The list with one bare presentation and `OneInputs`

Proofs of `AsksNoMore`, `AsksNoLess`, `RootFromBareList`. The mathematics is Guo Shaoyang's transport between presentations (`TargetBareTransport`, #2863); here it is applied under the quantifiers of `OneInputs`.
-/

noncomputable section
namespace TargetBareList
open Filter Paper TargetReconstruction
open scoped Topology

/-- The marked clause for all target labels gives the 26 directions, with the same reference. -/
theorem probes_of_marked {p N Z} {X : RawArray p N Z} {mix} {ι : Bare →ₗ[ℂ] X.R} {c β ref} (h : IsBare X mix ι) (hc : IsCutoff c)
    (k : TargetBareTransport.marked p N c β Z mix ref) : TargetBareTransport.probes p N c β Z mix ref := by
  intro m l u v f a t sep
  have q := k m (TargetBareTransport.faces a) u v f (TargetBareTransport.insert sep _)
  refine q.congr fun n => ?_
  obtain ⟨L, e⟩ := TargetBareTransport.physical_row h hc β n sep
  rw [e, e]
  congr 1
  simp [TargetBareTransport.evaluate, t, TargetBareTransport.same_target h]

/-- **The new list asks no more than `OneInputs`.** A presentation exists for every array (`presentation`). -/
theorem asksNoMore : AsksNoMore := by
  intro K I
  refine ⟨⟨I.P, I.even, I.estimates, ?_⟩, rfl⟩
  intro c q hc hq
  obtain ⟨z, hz, h⟩ := I.arrays c q hc hq
  refine ⟨z, hz, h.mono fun δ h s hs H r B hH hB => ?_⟩
  obtain ⟨t, v, ht, hv, e, he, a, ha, hK⟩ := h s hs H r B hH hB
  obtain ⟨X, ι, hX⟩ := TargetBareTransport.presentation a.blocks a.antisymmetric a.turns
  have f := (TargetBareTransport.fixed (ref := a.ref) hX I.P.cutoff (fun m => I.P.period _)).mp ⟨a, ha, rfl, rfl, rfl⟩
  obtain ⟨_, _, _, _, pr, b, s', co, ma, en⟩ := f
  exact ⟨t, v, ht, hv, e, he,
    { Z := a.Z, mix := a.mix, ref := a.ref, blocks := a.blocks, antisymmetric := a.antisymmetric, turns := a.turns,
      equivariant := a.equivariant, allowed := hK, X := X, ι := ι, bare := hX, probes := probes_of_marked hX I.P.cutoff s',
      bound := b, products := pr, comparison := co, many := ma, energy := en }, trivial⟩

/-- The array of `OneInputs` from one presentation (`TargetBareTransport.assemble`). Its reference is `ref ∘ faces`. -/
theorem array {K : References} {c p N β e} (a : Presented K c p N β e) (hc : IsCutoff c) :
    ∃ b : OneArray c p N β e, b.Products ∧ b.Z = a.Z ∧ b.mix = a.mix ∧ b.ref = a.ref.comp TargetBareTransport.faces :=
  TargetBareTransport.assemble a.bare hc a.blocks a.antisymmetric a.turns (TargetBareTransport.projected a.equivariant)
    a.products a.bound ((TargetBareTransport.probes_iff a.bare hc).mp a.probes) a.comparison a.many a.energy

/-- **The new list gives `OneInputs`**, for every condition `K` on the reference. -/
theorem asksNoLess : AsksNoLess := by
  intro K J
  refine ⟨⟨J.P, J.even, J.estimates, ?_⟩, rfl⟩
  intro c q hc hq
  obtain ⟨z, hz, h⟩ := J.arrays c q hc hq
  refine ⟨z, hz, h.mono fun δ h s hs H r B hH hB => ?_⟩
  obtain ⟨t, v, ht, hv, e, he, a, _⟩ := h s hs H r B hH hB
  obtain ⟨b, hb, _⟩ := array a J.P.cutoff
  exact ⟨t, v, ht, hv, e, he, b, hb⟩

/-- **`Paper.SuperYangMills` from the new list.** Conditional: the clauses of the list are open. -/
theorem root : RootFromBareList := fun K ⟨J⟩ => by
  obtain ⟨I, _⟩ := asksNoLess K J
  exact superYangMills_of_one ⟨I⟩

end TargetBareList
