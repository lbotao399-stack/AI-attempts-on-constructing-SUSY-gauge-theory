import TargetSectorTransfer.Charged

/-! Independent import, exact original type and both directions with no extra data. -/

namespace TransferAudit
open MeasureTheory TargetReconstruction TargetReconstruction.SectorTransfer

example : SectorCharges := sectorCharges

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V}

example (W : Wightman o T) (R : Regular T)
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V}
    (dec : Decomposes o T W P F) :
    (∃ Q Qstar, ChargeLaws o T δ δstar Q Qstar) ↔
      ∀ᵐ s ∂P, ∃ A B, ChargeLaws o (F s) δ δstar A B :=
  equivalence W R hb dec

example (W : Wightman o T) (R : Regular T) :
    (∃ Q Qstar, ChargeLaws o T δ δstar Q Qstar) ↔ Criteria o T δ δstar :=
  criterion W R

example (W : Wightman o T) {Q B Q' B' : Fin 2 → Module.End ℂ T.domain}
    (h : ChargeLaws o T δ δstar Q B) (h' : ChargeLaws o T δ δstar Q' B') :
    Q = Q' ∧ B = B' := SectorTransfer.unique W h h'

example {G : Points V} {d : Fin 4 → Module.End ℂ V}
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    (H : Euclidean o G) (L : WardLaws o G δ) (B : PointBrackets o G d δ) :
    ∃ (T : Theory V) (W : Wightman o T), Regular T ∧ Continues T G ∧
      (∀ v, IsNull G v → ∀ f, T.field v f = 0) ∧ Carries o T δ (dual o δ) ∧
      ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (F : S → Theory V),
        Decomposes o T W P F ∧ ∀ᵐ s ∂P, Carries o (F s) δ (dual o δ) :=
  charged hb H L B

end TransferAudit
