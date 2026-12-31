import TargetReconstruction.ChargeExtension.Nodes
import TargetReconstruction.Root.AlgebraBracket
import TargetReconstruction.Root.AlgebraMomentum

namespace TargetReconstruction.Extension
open Complex Paper Algebra
open scoped InnerProductSpace ComplexConjugate
noncomputable section

namespace Core

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}
  {δ δstar : Fin 2 → V →ₗ[ℂ] V} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}

/-- The adjoint charges transform with the conjugate spin matrix on words. -/
theorem star_cov (W : Wightman o T) (D : WordCharges o T δ δstar Q Qstar)
    (a : Space) (A : SL2) (α : Fin 2) (x y : Algebra.Core T)
    (hx : T.poincare a A (ev T x) = ev T y) :
    T.poincare a A (Qstar α x.val) = ∑ β, conj ((A⁻¹).val α β) • Qstar β y.val := by
  let U := T.poincare a A
  apply (U.surjective.denseRange.dense_image U.continuous (show Dense (Set.range (ev T)) from dense W)).eq_of_inner_left ℂ
  rintro _ ⟨_,⟨u,rfl⟩,rfl⟩
  obtain ⟨v,hv⟩ := moved W a A u
  change ⟪U (Qstar α x.val), U (ev T u)⟫_ℂ = ⟪_, T.poincare a A (ev T u)⟫_ℂ
  rw [U.inner_map_map, hv]
  change ⟪Qstar α x.val, (u.val:T.H)⟫_ℂ = ⟪_, (v.val:T.H)⟫_ℂ
  rw [D.adjoint α _ x.property _ u.property, ← U.inner_map_map (x.val:T.H) (Q α u.val)]
  change ⟪T.poincare a A (ev T x), T.poincare a A (Q α u.val)⟫_ℂ = _
  rw [hx, D.covariant a A α _ u.property v.val hv, inner_sum, sum_inner]
  simp only [inner_smul_right, inner_smul_left, starRingEnd_self_apply,
    D.adjoint _ _ y.property _ v.property]
  rfl

/-- Both families annihilate the vacuum. -/
theorem vacuum (W : Wightman o T) (U : T.Unique) (D : WordCharges o T δ δstar Q Qstar)
    (α : Fin 2) : Q α (vac W).val = 0 ∧ Qstar α (vac W).val = 0 := by
  have i : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  constructor
  · apply vac_zero W U
    · intro a
      rw [D.covariant a 1 α _ (vac W).property (vac W).val (W.vacuum_invariant a 1)]
      simp [Matrix.one_apply,ite_smul]
    · rw [D.covariant 0 (-1) α _ (vac W).property (vac W).val (W.vacuum_invariant _ _)]
      simp [i,Matrix.one_apply,ite_smul]
  · apply vac_zero W U
    · intro a
      rw [star_cov W D a 1 α _ (vac W) (W.vacuum_invariant a 1)]
      simp [Matrix.one_apply,ite_smul,apply_ite]
    · rw [star_cov W D 0 (-1) α _ (vac W) (W.vacuum_invariant _ _)]
      simp [i,Matrix.one_apply,ite_smul,apply_ite]

/-- The charge and its adjoint have the same parity. -/
theorem odd_pair (W : Wightman o T) (U : T.Unique) (D : WordCharges o T δ δstar Q Qstar)
    (α : Fin 2) : Algebra.Odd o T (Q α) (δ α) ∧ Algebra.Odd o T (Qstar α) (δstar α) := by
  have i : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  refine ⟨⟨fun _ => (vacuum W U D α).1,?_,D.variation α⟩,
    ⟨fun _ => (vacuum W U D α).2,?_,D.variation_star α⟩⟩
  · intro x y h
    rw [D.covariant 0 (-1) α _ x.property y.val h]
    simp [i,Matrix.one_apply,ite_smul]
  · intro x y h
    rw [star_cov W D 0 (-1) α x y h]
    simp [i,Matrix.one_apply,ite_smul,apply_ite]

/-- The mixed label variation gives precisely the field term in the momentum derivation. -/
theorem mixed_step (W : Wightman o T)
    (F : ∀ α β v (f : Test) (df : Fin 4 → Test),
      (∀ μ x, df μ x = fderiv ℝ f x (dir μ)) → ∀ ψ : T.domain,
      T.field (δ α (δstar β v)) f ψ + T.field (δstar β (δ α v)) f ψ =
        (2 * I : ℂ) • ∑ μ, sigma μ α β • T.field v (df μ) ψ)
    (α β : Fin 2) (v : V) (f : Test) (x r : Algebra.Core T) (hr : total W α β x = ev T r) :
    total W α β (phi T v f x) = ev T (phi T v f r +
      (phi T (δ α (δstar β v)) f x + phi T (δstar β (δ α v)) f x)) := by
  obtain ⟨g,hg⟩ := Deriv.exists_conj_test f
  apply (show Dense (Set.range (ev T)) from dense W).eq_of_inner_right ℂ
  rintro _ ⟨u,rfl⟩
  let ψ := u.val
  let a : T.H := T.field (o.star v) g ψ
  have h (μ : Fin 4) :
      ⟪ev T u,T.momentum μ (ev T (phi T v f x))⟫_ℂ =
      ⟪a,T.momentum μ (ev T x)⟫_ℂ + I * ⟪ev T u,T.field v (grad (dir μ) f) x.val⟫_ℂ :=
    comm W μ v f g hg ψ x.val
  have he : ⟪ev T u,ev T (phi T v f r)⟫_ℂ = ⟪a,total W α β x⟫_ℂ := by
    rw [hr]
    exact (adj W v f g hg ψ r.val).symm
  rw [total_inner,map_add,inner_add_right,he,total_inner]
  change _ = _ + ⟪ev T u, (↑(T.field (δ α (δstar β v)) f x.val +
    T.field (δstar β (δ α v)) f x.val) : T.H)⟫_ℂ
  rw [F α β v f (fun μ => grad (dir μ) f) (fun _ _ => rfl)]
  simp only [h,Submodule.coe_smul_of_tower,
    Submodule.coe_sum,inner_smul_right,inner_sum,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  ring

/-- The pure label variation gives the field identity for the zero operator. -/
theorem pure_step
    (F : ∀ α β v f (ψ : T.domain), T.field (δ α (δ β v)) f ψ + T.field (δ β (δ α v)) f ψ = 0)
    (α β : Fin 2) (v : V) (f : Test) (x r : Algebra.Core T) (hr : (0 : T.H) = ev T r) :
    (0 : T.H) = ev T (phi T v f r +
      (phi T (δ α (δ β v)) f x + phi T (δ β (δ α v)) f x)) := by
  have h : r = 0 := ev_inj (by rw [← hr,map_zero])
  rw [h,map_zero,zero_add]
  exact congrArg T.domain.subtype (F α β v f x.val).symm

end Core

/-- The charges preserve the word span and satisfy the supersymmetry laws there. -/
theorem coreNode : CoreNode := by
  intro V _ _ o T δ δstar Q Qstar W _ U D F G
  choose A hA a using fun α => action W (Core.odd_pair W U D α).1
  choose B hB b using fun α => action W (Core.odd_pair W U D α).2
  have hadj (α : Fin 2) (x y : Algebra.Core T) :
      ⟪ev T (B α x), ev T y⟫_ℂ = ⟪ev T x, ev T (A α y)⟫_ℂ := by
    rw [← hB, ← hA]
    exact D.adjoint α _ x.property _ y.property
  refine ⟨A, B, fun α x => ⟨(hA α x).symm, (hB α x).symm⟩, ?_, hadj, ?_, ?_, ?_, ?_⟩
  · intro α x hx
    have he : x = vac W := ev_inj hx
    rw [he]
    exact ⟨(a α).zero, (b α).zero⟩
  · intro α β x y
    have swap : ⟪ev T (A β x), ev T (A α y)⟫_ℂ = ⟪ev T x, ev T (B β (A α y))⟫_ℂ := by
      simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (hadj β (A α y) x).symm
    rw [hadj, swap, ← total_inner W,
      identify (a α) (b β) _ (total_zero W α β) (Core.mixed_step W F α β), map_add, inner_add_right]
  · intro α β x y
    have h := identify (a α) (a β) 0 rfl (Core.pure_step G α β) y
    rw [hadj, hadj, ← inner_add_right, ← map_add, ← h, LinearMap.zero_apply, inner_zero_right]
  · intro α v f x
    rw [(a α).rule, add_sub_cancel_left]
  · intro α v f x
    rw [(b α).rule, add_sub_cancel_left]

end
end TargetReconstruction.Extension
