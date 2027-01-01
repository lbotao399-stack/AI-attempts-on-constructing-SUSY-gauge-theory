import TargetSectorTransfer.Pull
import TargetSectorTransfer.Adjoint

/-! The central spin element anticommutes with both charges on the entire domain. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

open Ward.Operator

theorem spin (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (α : Fin 2) (x : T.domain) : move W 0 (-1) (Q α x) = -Q α (move W 0 (-1) x) := by
  have hi : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  rw [move_charge W D]
  simp [hi, Matrix.one_apply, ite_smul]

theorem spin_star (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (α : Fin 2) (x : T.domain) :
    move W 0 (-1) (Qstar α x) = -Qstar α (move W 0 (-1) x) := by
  have iso (u v : T.domain) :
      ⟪move W 0 (-1) u,move W 0 (-1) v⟫_ℂ = ⟪u,v⟫_ℂ :=
    (T.poincare 0 (-1)).inner_map_map (u:T.H) (v:T.H)
  apply ext_inner_right ℂ
  intro y
  obtain ⟨z,rfl⟩ := onto W (-1) y
  rw [iso, adj D, inner_neg_left, adj D, ← inner_neg_right, ← spin W D, iso]

theorem reverse_sign (W : Wightman o T) {q : Module.End ℂ T.domain}
    {d : Module.End ℂ V}
    (h : ∀ x, move W 0 (-1) (q x) = -q (move W 0 (-1) x))
    (r : ∀ v f x, q (T.field v f x) - T.field (o.par v) f (q x) = T.field (d v) f x)
    (v : V) (f : Test) (y : T.domain) :
    T.field (o.par (d v)) f y = -T.field (d (o.par v)) f y := by
  obtain ⟨x,rfl⟩ := onto W (-1) y
  have u (b : V) (z : T.domain) :
      move W 0 (-1) (T.field b f z) = T.field (o.par b) f (move W 0 (-1) z) :=
    move_field W 0 isConj_neg_one b (f := f) (g := f) (by simp [lorentz_neg_one]) z
  have e := congrArg (move W 0 (-1)) (r v f x)
  rw [map_sub, h, u, u, h, map_neg, u] at e
  rw [← e, ← r]
  abel

end
end TargetReconstruction.SectorTransfer
