import TargetSectorTransfer.Criteria
import TargetReconstruction.ChargeExtension

/-! Charges on words of a mixture.

We use the action and energy arguments of TargetReconstruction.ChargeExtension.Core
(Hope7Happiness, Claude Opus 5.6). The word formula here gives the zero
on the specified vacuum directly, even when the fixed space is larger. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

open Algebra
variable {A B : Fin 2 → T.domain →ₗ[ℂ] T.H}

/-- Keep the value at the vacuum when producing the two word operators. -/
theorem with_zero (W : Wightman o T) (C : Criteria o T δ δstar) :
    ∃ A B : Fin 2 → T.domain →ₗ[ℂ] T.H, WordCharges o T δ δstar A B ∧
      ∀ α, A α (vac W).val = 0 ∧ B α (vac W).val = 0 := by
  obtain ⟨A,B,h,e⟩ := Ward.operatorNode Ward.adjointNode V o T W δ C.ward C.rotation
  refine ⟨A,B,replace_star h C.star,fun α => ?_⟩
  exact e α [] (vac W).val rfl

theorem odd_both (W : Wightman o T) (D : WordCharges o T δ δstar A B)
    (α : Fin 2) (z : A α (vac W).val = 0 ∧ B α (vac W).val = 0) :
    Odd o T (A α) (δ α) ∧ Odd o T (B α) (δstar α) := by
  have i : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  refine ⟨⟨fun _ => z.1,?_,D.variation α⟩,⟨fun _ => z.2,?_,D.variation_star α⟩⟩
  · intro x y h
    rw [D.covariant 0 (-1) α _ x.property y.val h]
    simp [i, Matrix.one_apply, ite_smul]
  · intro x y h
    rw [Extension.Core.star_cov W D 0 (-1) α x y h]
    simp [i, Matrix.one_apply, ite_smul, apply_ite]

/-- Compute the brackets on the word span before taking any graph limits. -/
theorem on_core (W : Wightman o T) (C : Criteria o T δ δstar)
    (D : WordCharges o T δ δstar A B)
    (z : ∀ α, A α (vac W).val = 0 ∧ B α (vac W).val = 0) :
    ∃ a b, Extension.CoreLaws o T δ δstar A B a b := by
  choose a ha ra using fun α => action W (odd_both W D α (z α)).1
  choose b hb rb using fun α => action W (odd_both W D α (z α)).2
  have ab (α : Fin 2) (x y : Algebra.Core T) :
      ⟪ev T (b α x),ev T y⟫_ℂ = ⟪ev T x,ev T (a α y)⟫_ℂ := by
    rw [← hb, ← ha]
    exact D.adjoint α _ x.property _ y.property
  have ba (α : Fin 2) (x y : Algebra.Core T) :
      ⟪ev T (a α x),ev T y⟫_ℂ = ⟪ev T x,ev T (b α y)⟫_ℂ := by
    simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (ab α y x).symm
  refine ⟨a,b,fun α x => ⟨(ha α x).symm,(hb α x).symm⟩,?_,ab,?_,?_,?_,?_⟩
  · intro α x hx
    have ex : x = vac W := ev_inj hx
    rw [ex]
    exact ⟨(ra α).zero, (rb α).zero⟩
  · intro α β x y
    have hy := identify (ra α) (rb β) _ (total_zero W α β)
      (Extension.Core.mixed_step W (Criteria.mixed_eq W C) α β) y
    rw [ab, ba, ← inner_add_right, ← map_add, ← hy, total_inner]
  · intro α β x y
    have hy := identify (ra α) (ra β) 0 rfl
      (Extension.Core.pure_step (Criteria.pure_eq W C) α β) y
    rw [ab, ab, ← inner_add_right, ← map_add, ← hy, LinearMap.zero_apply, inner_zero_right]
  · intro α v f x
    rw [(ra α).rule, add_sub_cancel_left]
  · intro α v f x
    rw [(rb α).rule, add_sub_cancel_left]

end
end TargetReconstruction.SectorTransfer
