import TargetReconstruction.Root.Laws

/-! Put the spin sum into one continuous linear map of Schwartz functions. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- One smearing operator per ordered spin pair. -/
def diffOp (α β : Fin 2) : Test →L[ℂ] Test :=
  (2 * I : ℂ) • ∑ μ, sigma μ α β • Laws.partialTest μ

/-- The sum of the two label variations. -/
def mix (δ δstar : Fin 2 → Module.End ℂ V) (α β : Fin 2) : Module.End ℂ V :=
  (δ α).comp (δstar β) + (δstar β).comp (δ α)

def smears (W : Wightman o T) (v : V) (x : T.domain) : Test →ₗ[ℂ] T.domain where
  toFun f := T.field v f x
  map_add' f g := by simpa using W.linear v 1 f g x
  map_smul' z f := by
    have hz : T.field v 0 x = 0 := by simpa using W.linear v 1 0 0 x
    simpa [hz] using W.linear v z f 0 x

theorem smear_eq (W : Wightman o T) (α β : Fin 2) (v : V) (f : Test) (x : T.domain) :
    T.field v (diffOp α β f) x =
      (2 * I : ℂ) • ∑ μ, sigma μ α β • T.field v (Laws.partialTest μ f) x := by
  change smears W v x (diffOp α β f) = _
  simp only [diffOp, smul_apply, sum_apply,
    map_smul, map_sum]
  rfl

theorem mix_eq (W : Wightman o T) (δ δstar : Fin 2 → Module.End ℂ V)
    (α β : Fin 2) (v : V) (f : Test) (x : T.domain) :
    Laws.op W f (mix δ δstar α β v) x =
      T.field (δ α (δstar β v)) f x + T.field (δstar β (δ α v)) f x := by
  rw [mix, LinearMap.add_apply, map_add]
  rfl

end
end TargetReconstruction.SectorTransfer
