import TargetSectorTransfer.Points
import TargetSectorTransfer.Family

/-! Choose the average and the charged sectors starting from identities at distinct points. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- There is exactly one ordered pair of charge families with the specified variations. -/
def Carries (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → Module.End ℂ V) : Prop :=
  ∃ Q Qstar, ChargeLaws o T δ δstar Q Qstar ∧
    ∀ A B, ChargeLaws o T δ δstar A B → Q = A ∧ Qstar = B

theorem carries (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar) :
    Carries o T δ δstar := ⟨Q,Qstar,D,fun _ _ C => unique W D C⟩

/-- The only inputs beyond the countable label span are the Euclidean clauses,
a Ward identity with its rotation law, and three pointwise rules for the brackets.
The conclusion does not identify the charges with limits of current integrals. -/
theorem charged {G : Points V} {d : Fin 4 → Module.End ℂ V}
    (hb : ∃ b : ℕ → V, Submodule.span ℂ (Set.range b) = ⊤)
    (H : Euclidean o G) (L : WardLaws o G δ) (B : PointBrackets o G d δ) :
    ∃ (T : Theory V) (W : Wightman o T), Regular T ∧ Continues T G ∧
      (∀ v, IsNull G v → ∀ f, T.field v f = 0) ∧ Carries o T δ (dual o δ) ∧
      ∃ (S : Type) (_ : MeasurableSpace S) (P : Measure S) (F : S → Theory V),
        Decomposes o T W P F ∧ ∀ᵐ s ∂P, Carries o (F s) δ (dual o δ) := by
  obtain ⟨T,W,R,K,N,S,m,P,F,dec,push⟩ := reconstruct H hb
  obtain ⟨q,r,D⟩ := from_points H W R K N B L
  refine ⟨T,W,R,K,N,carries W D,S,m,P,F,dec,?_⟩
  filter_upwards [push _ _ q r D] with s h
  obtain ⟨_,_,a⟩ := h
  exact carries (dec.wightman s) a

#print axioms TargetReconstruction.SectorTransfer.charged

end
end TargetReconstruction.SectorTransfer
