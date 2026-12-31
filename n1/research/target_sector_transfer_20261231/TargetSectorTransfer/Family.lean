import TargetSectorTransfer.Result
import TargetReconstruction.VacuumSectors

/-! Apply the transfer to the actual sector decomposition and the reconstructed average. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- One decomposition works for every fixed choice of the laws in the average.
The exceptional set for charges may depend on that choice. -/
theorem family (W : Wightman o T) (R : Regular T)
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) :
    ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (F : S → Theory V),
      Decomposes o T W P F ∧
      ∀ (d e : Fin 2 → Module.End ℂ V) (A B : Fin 2 → Module.End ℂ T.domain),
        ChargeLaws o T d e A B →
        ∀ᵐ s ∂P, ∃ a b : Fin 2 → Module.End ℂ (F s).domain, ChargeLaws o (F s) d e a b := by
  obtain ⟨S,m,P,F,h⟩ := sectors V o T W R hb
  exact ⟨S,m,P,F,h,sectorCharges V o T W R hb S P F h⟩

/-- The average and the family can be chosen from the Euclidean data alone.
The charge law remains a premise of the last implication. -/
theorem reconstruct {G : Points V} (h : Euclidean o G)
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤) :
    ∃ (T : Theory V) (W : Wightman o T), Regular T ∧ Continues T G ∧
      (∀ v, IsNull G v → ∀ f, T.field v f = 0) ∧
      ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (F : S → Theory V),
        Decomposes o T W P F ∧
        ∀ (d e : Fin 2 → Module.End ℂ V) (A B : Fin 2 → Module.End ℂ T.domain),
          ChargeLaws o T d e A B →
          ∀ᵐ s ∂P, ∃ a b : Fin 2 → Module.End ℂ (F s).domain, ChargeLaws o (F s) d e a b := by
  obtain ⟨T,W,R,C,N⟩ := reconstruction V o G h
  exact ⟨T,W,R,C,N,family W R hb⟩

#print axioms TargetReconstruction.SectorTransfer.reconstruct

end
end TargetReconstruction.SectorTransfer
