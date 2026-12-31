import TargetReconstruction.WardInputs.OperatorWords

/-! Identify the supplied adjoint variation as a field without assuming injectivity. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- The adjoint law, in the inner product induced on the common domain. -/
theorem adj (D : ChargeLaws o T δ δstar Q Qstar) (α : Fin 2) (x y : T.domain) :
    ⟪Qstar α x,y⟫_ℂ = ⟪x,Q α y⟫_ℂ := D.adjoint α x y

theorem adj' (D : ChargeLaws o T δ δstar Q Qstar) (α : Fin 2) (x y : T.domain) :
    ⟪Q α x,y⟫_ℂ = ⟪x,Qstar α y⟫_ℂ := by
  simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (adj D α y x).symm

/-- The equality holds as operators. It need not hold in the label space. -/
theorem star_field (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (α : Fin 2) (v : V) (f : Test) :
    T.field (δstar α v) f = T.field (o.adjointVariation (δ α) v) f := by
  obtain ⟨g,hg⟩ := Deriv.exists_conj_test f
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  have ha (u z : T.domain) :
      ⟪T.field (o.par v) f u,z⟫_ℂ = ⟪u,T.field (o.star (o.par v)) g z⟫_ℂ :=
    W.adjoint _ _ _ _ _ hg
  rw [← D.variation_star, inner_sub_left, adj D, ha, adj D,
    Ward.Operator.adjoint_letter W _ _ _ _ hg, ← D.variation,
    inner_sub_right, neg_sub, Ward.Operator.par_adj W _ _ _ hg]

end
end TargetReconstruction.SectorTransfer
