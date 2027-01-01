import TargetSectorTransfer.Fixed
import TargetSectorTransfer.Average

/-! Uniqueness on the full domain from charge adjointness and cyclicity. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

open SectorIdentity
variable {A B : Fin 2 → Module.End ℂ T.domain}

/-- The adjoint charge is also determined on the vacuum words. -/
theorem star_acts (D : ChargeLaws o T δ δstar Q Qstar) (α : Fin 2)
    (u : T.domain) (hu : Qstar α u = 0) (w : Word V) :
    Qstar α (T.word w u) = T.vary o (δstar α) w u := by
  induction w with
  | nil => exact hu
  | cons e w ih =>
    exact (sub_eq_iff_eq_add.mp (D.variation_star α e.1 e.2 (T.word w u))).trans
      (by rw [ih]; rfl)

/-- Uniqueness uses the algebra on the vacuum and the adjoint operation on words.
No domain completion is needed. -/
theorem unique (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (C : ChargeLaws o T δ δstar A B) : Q = A ∧ Qstar = B := by
  have hv : ∀ a, T.poincare a 1 (vac W) = vac W := fun a => W.vacuum_invariant a 1
  have e : Q = A := by
    funext α
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply by_words W
    intro w
    rw [← D.adjoint, ← C.adjoint, star_acts D α _ (fixed D α _ hv).2,
      star_acts C α _ (fixed C α _ hv).2]
  subst A
  refine ⟨rfl, ?_⟩
  funext α
  apply LinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  exact (D.adjoint α x y).trans (C.adjoint α x y).symm

end
end TargetReconstruction.SectorTransfer
