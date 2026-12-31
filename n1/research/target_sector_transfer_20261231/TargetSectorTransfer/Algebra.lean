import TargetSectorTransfer.Relations
import TargetSectorTransfer.Sign
import TargetSectorTransfer.Smear
import TargetReconstruction.Root.AlgebraMomentum

/-! Recover the field identities of the variations from the algebra on the whole domain. -/

namespace TargetReconstruction.SectorTransfer
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → Module.End ℂ V} {Q Qstar : Fin 2 → Module.End ℂ T.domain}

theorem pure (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (α β : Fin 2) (v : V) (f : Test) :
    Laws.op W f (mix δ δ α β v) = 0 := by
  apply LinearMap.ext
  intro x
  have h := bracket (D.variation α) (D.variation β)
    (reverse_sign W (spin W D α) (D.variation α))
    (reverse_sign W (spin W D β) (D.variation β)) v f x
  rw [pure_eq D, pure_eq D, map_zero, zero_add] at h
  rw [mix_eq]
  exact h.symm

/-- The spin sum in the momentum commutator acts on the test function. -/
theorem commute (W : Wightman o T) (α β : Fin 2) (v : V)
    (f g : Test) (hg : ∀ z, g z = conj (f z)) (x y : T.domain) :
    2 * ∑ μ, sigma μ α β * ⟪(x:T.H), T.momentum μ (T.field v f y)⟫_ℂ =
      2 * (∑ μ, sigma μ α β * ⟪(T.field (o.star v) g x:T.H), T.momentum μ y⟫_ℂ) +
        ⟪x,T.field v (diffOp α β f) y⟫_ℂ := by
  have h (μ : Fin 4) :
      ⟪(x:T.H), T.momentum μ (T.field v f y)⟫_ℂ =
        ⟪(T.field (o.star v) g x:T.H), T.momentum μ y⟫_ℂ +
          I * ⟪x,T.field v (Laws.partialTest μ f) y⟫_ℂ :=
    Algebra.comm W μ v f g hg x y
  rw [smear_eq W]
  simp only [h, inner_smul_right, inner_sum, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  ring

/-- Evaluate the mixed bracket in two ways on a field applied to an arbitrary domain vector. -/
theorem mixed (W : Wightman o T) (D : ChargeLaws o T δ δstar Q Qstar)
    (α β : Fin 2) (v : V) (f : Test) :
    Laws.op W f (mix δ δstar α β v) = Laws.op W (diffOp α β f) v := by
  obtain ⟨g,hg⟩ := Deriv.exists_conj_test f
  apply LinearMap.ext
  intro y
  apply ext_inner_left ℂ
  intro x
  have e := mixed_pair D α β x (T.field v f y)
  have b := bracket (D.variation α) (D.variation_star β)
    (reverse_sign W (spin W D α) (D.variation α))
    (reverse_sign W (spin_star W D β) (D.variation_star β)) v f y
  have a (z : T.domain) : ⟪x,T.field v f z⟫_ℂ = ⟪T.field (o.star v) g x,z⟫_ℂ :=
    (Algebra.adj W v f g hg x z).symm
  rw [b, inner_add_right, a, mixed_pair D, commute W α β v f g hg] at e
  rw [mix_eq]
  exact add_left_cancel e

end
end TargetReconstruction.SectorTransfer
