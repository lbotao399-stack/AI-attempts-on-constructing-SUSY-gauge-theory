import TargetSectorTransfer.Adjoint

/-! Write the mixed and pure algebra using the operator brackets on the domain. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

/-- Domain form of the mixed identity, with the original order of the spin indices. -/
theorem mixed_pair (D : ChargeLaws o T δ δstar Q Qstar) (α β : Fin 2)
    (x y : T.domain) :
    ⟪x,Q α (Qstar β y) + Qstar β (Q α y)⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪(x:T.H), T.momentum μ y⟫_ℂ := by
  rw [inner_add_right, ← adj D α x, ← adj' D β x]
  exact D.algebra α β x y

theorem pure_eq (D : ChargeLaws o T δ δstar Q Qstar) (α β : Fin 2) (y : T.domain) :
    Q α (Q β y) + Q β (Q α y) = 0 := by
  apply ext_inner_left ℂ
  intro x
  rw [inner_add_right, ← adj D α x, ← adj D β x, inner_zero_right]
  exact D.algebra_zero α β x y

/-- Expand both variations before cancelling the cross terms. -/
theorem bracket {q r : Module.End ℂ T.domain} {d b : Module.End ℂ V}
    (hq : ∀ v f x, q (T.field v f x) - T.field (o.par v) f (q x) = T.field (d v) f x)
    (hr : ∀ v f x, r (T.field v f x) - T.field (o.par v) f (r x) = T.field (b v) f x)
    (hd : ∀ v f x, T.field (o.par (d v)) f x = -T.field (d (o.par v)) f x)
    (hb : ∀ v f x, T.field (o.par (b v)) f x = -T.field (b (o.par v)) f x)
    (v : V) (f : Test) (x : T.domain) :
    q (r (T.field v f x)) + r (q (T.field v f x)) =
      T.field v f (q (r x) + r (q x)) +
        (T.field (d (b v)) f x + T.field (b (d v)) f x) := by
  have a := fun u t y => sub_eq_iff_eq_add.mp (hq u t y)
  have c := fun u t y => sub_eq_iff_eq_add.mp (hr u t y)
  rw [c, a, map_add, map_add, a, a, c, c, Algebra.par_twice, hd, hb, map_add]
  abel

end
end TargetReconstruction.SectorTransfer
