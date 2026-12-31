import TargetSectorTransfer.Smear
import TargetReconstruction.Statements.WardInputs

/-! Transfer all the label and smearing identities with the same exceptional set. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

variable {S : Type} [MeasurableSpace S] {P : Measure S} {F : S → Theory V} {W : Wightman o T}

/-- The identity at a fixed spin pair needs just one continuous map of tests. -/
theorem pass_mixed (dec : Decomposes o T W P F) {b : ℕ → V}
    (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (h : ∀ α β v f, Laws.op W f (mix δ δstar α β v) = Laws.op W (diffOp α β f) v) :
    ∀ᵐ s ∂P, ∀ α β v (f : Test) (df : Fin 4 → Test),
      (∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) →
      ∀ x : (F s).domain,
      (F s).field (δ α (δstar β v)) f x + (F s).field (δstar β (δ α v)) f x =
        (2 * I : ℂ) • ∑ μ, sigma μ α β • (F s).field v (df μ) x := by
  refine ae_all_iff.mpr fun α => ae_all_iff.mpr fun β => ?_
  filter_upwards [Laws.transfer dec hb (mix δ δstar α β) LinearMap.id (diffOp α β) (h α β)]
    with s e v f df hg x
  have eq : df = fun μ => Laws.partialTest μ f := funext (Laws.gradient hg)
  rw [eq, ← mix_eq (dec.wightman s), e, LinearMap.id_apply]
  exact smear_eq (dec.wightman s) α β v f x

theorem pass_pure (dec : Decomposes o T W P F) {b : ℕ → V}
    (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (h : ∀ α β v f, Laws.op W f (mix δ δ α β v) = 0) :
    ∀ᵐ s ∂P, ∀ α β v f (x : (F s).domain),
      (F s).field (δ α (δ β v)) f x + (F s).field (δ β (δ α v)) f x = 0 := by
  filter_upwards [Laws.kernel dec hb] with s e α β v f x
  rw [← mix_eq (dec.wightman s), e _ (h α β v)]
  rfl

theorem pass_star (dec : Decomposes o T W P F) {b : ℕ → V}
    (hb : Submodule.span ℂ (Set.range b) = ⊤)
    (h : ∀ α v f, T.field (δstar α v) f = T.field (o.adjointVariation (δ α) v) f) :
    ∀ᵐ s ∂P, ∀ α v f, (F s).field (δstar α v) f =
      (F s).field (o.adjointVariation (δ α) v) f := by
  exact ae_all_iff.mpr fun α =>
    Laws.transfer dec hb (δstar α) (o.adjointVariation (δ α)) (ContinuousLinearMap.id ℂ Test) (h α)

end
end TargetReconstruction.SectorTransfer
