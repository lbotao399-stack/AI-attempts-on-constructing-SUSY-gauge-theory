import TargetSectorTransfer.Words
import TargetSectorTransfer.Algebra

/-! Identities on fields and on the vacuum which characterize the charge laws. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- All clauses can be tested without introducing an operator on smooth vectors. -/
structure Criteria (o : Ops V) (T : Theory V) (δ δstar : Fin 2 → Module.End ℂ V) : Prop where
  ward : ∀ α, Ward.Vanishes o T (δ α)
  rotation : Ward.Rotates o T δ
  star : ∀ α v f, T.field (δstar α v) f = T.field (o.adjointVariation (δ α) v) f
  mixed : ∀ α β v f, T.field (mix δ δstar α β v) f = T.field v (diffOp α β f)
  pure : ∀ α β v f, T.field (mix δ δ α β v) f = 0

theorem necessary (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar) :
    Criteria o T δ δstar :=
  ⟨vanishes W D, rotates W D, star_field W D, mixed W D, pure W D⟩

theorem Criteria.mixed_eq (W : Wightman o T) (C : Criteria o T δ δstar) (α β : Fin 2)
    (v : V) (f : Test) (df : Fin 4 → Test)
    (hg : ∀ μ x, df μ x = fderiv ℝ f x (EuclideanSpace.single μ 1)) (x : T.domain) :
    T.field (δ α (δstar β v)) f x + T.field (δstar β (δ α v)) f x =
      (2 * I : ℂ) • ∑ μ, sigma μ α β • T.field v (df μ) x := by
  have eq : df = fun μ => Laws.partialTest μ f := funext (Laws.gradient hg)
  rw [eq, ← mix_eq W]
  exact (DFunLike.congr_fun (C.mixed α β v f) x).trans (smear_eq W α β v f x)

theorem Criteria.pure_eq (W : Wightman o T) (C : Criteria o T δ δstar) (α β : Fin 2)
    (v : V) (f : Test) (x : T.domain) :
    T.field (δ α (δ β v)) f x + T.field (δ β (δ α v)) f x = 0 := by
  rw [← mix_eq W]
  exact DFunLike.congr_fun (C.pure α β v f) x

end
end TargetReconstruction.SectorTransfer
