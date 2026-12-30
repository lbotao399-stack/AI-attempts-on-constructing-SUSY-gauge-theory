import TargetReconstruction.Root.AlgebraCore

set_option linter.unusedSectionVars false

namespace TargetReconstruction.Algebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

variable {j : (Field → ℂ) →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V}
  {z y w : ℂ} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}

/-- The adjoint charges transform with the conjugate spin matrix on words. -/
theorem star_cov (W : Wightman o T) (D : Charges o T j δ δstar z y Q Qstar)
    (a : Space) (A : SL2) (α : Fin 2) (x y : Core T)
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

/-- An odd translation-invariant vector vanishes in a sector with a unique vacuum. -/
theorem vac_zero (W : Wightman o T) (U : T.Unique) (u : T.H)
    (ht : ∀ a, T.poincare a 1 u = u) (hs : T.poincare 0 (-1) u = -u) : u = 0 := by
  obtain ⟨c,hc⟩ := U u ht
  have he : u = -u := by
    simpa only [hc,map_smul,W.vacuum_invariant] using hs
  have h : (2:ℂ) • u = 0 := by rw [two_smul,← sub_neg_eq_add,← he,sub_self]
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

/-- Both families annihilate the vacuum. -/
theorem vacuum (W : Wightman o T) (U : T.Unique) (D : Charges o T j δ δstar z y Q Qstar)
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

/-- The data needed to restrict an odd charge to words. -/
structure Odd (o : Ops V) (T : Theory V) (q : T.domain →ₗ[ℂ] T.H) (d : V →ₗ[ℂ] V) : Prop where
  zero : ∀ W : Wightman o T, q (vac W).val = 0
  sign : ∀ x y : Core T, T.poincare 0 (-1) (ev T x) = ev T y →
    T.poincare 0 (-1) (q x.val) = -q y.val
  rule : ∀ v (f g : Test), (∀ x, g x = conj (f x)) → ∀ ψ ∈ T.words Set.univ, ∀ χ ∈ T.words Set.univ,
    ⟪(ψ:T.H), q (T.field v f χ)⟫_ℂ - ⟪(T.field (o.star (o.par v)) g ψ : T.H), q χ⟫_ℂ = ⟪(ψ:T.H), T.field (d v) f χ⟫_ℂ

/-- The charge and its adjoint have the same parity. -/
theorem odd_pair (W : Wightman o T) (U : T.Unique) (D : Charges o T j δ δstar z y Q Qstar)
    (α : Fin 2) : Odd o T (Q α) (δ α) ∧ Odd o T (Qstar α) (δstar α) := by
  have i : (-1 : SL2)⁻¹ = -1 := inv_eq_of_mul_eq_one_right (by simp)
  refine ⟨⟨fun _ => (vacuum W U D α).1,?_,D.variation α⟩,
    ⟨fun _ => (vacuum W U D α).2,?_,D.variation_star α⟩⟩
  · intro x y h
    rw [D.covariant 0 (-1) α _ x.property y.val h]
    simp [i,Matrix.one_apply,ite_smul]
  · intro x y h
    rw [star_cov W D 0 (-1) α x y h]
    simp [i,Matrix.one_apply,ite_smul,apply_ite]

variable {q : T.domain →ₗ[ℂ] T.H} {d : V →ₗ[ℂ] V}

/-- The weak variation determines the next vector whenever the previous one belongs to the core. -/
theorem step (W : Wightman o T) (O : Odd o T q d) (x y : Core T) (hy : q x.val = ev T y)
    (v : V) (f : Test) :
    q (phi T v f x).val = ev T (phi T (o.par v) f y + phi T (d v) f x) := by
  obtain ⟨g,hg⟩ := Deriv.exists_conj_test f
  apply (show Dense (Set.range (ev T)) from dense W).eq_of_inner_right ℂ
  rintro _ ⟨u,rfl⟩
  rw [map_add,inner_add_right,add_comm]
  have h := O.rule v f g hg _ u.property _ x.property
  change q x.val = (y.val:T.H) at hy
  rw [hy,adj W _ f g hg] at h
  exact sub_eq_iff_eq_add.mp h

/-- Restriction of an odd charge to a linear endomorphism of the core. -/
theorem restrict_charge (W : Wightman o T) (O : Odd o T q d) :
    ∃ A : Module.End ℂ (Core T), ∀ x, q x.val = ev T (A x) := by
  have h (x : Core T) : ∃ y, q x.val = ev T y := by
    induction x using induction_core W with
    | hv => exact ⟨0,by rw [O.zero W,map_zero]⟩
    | hf v f x ih =>
      obtain ⟨y,hy⟩ := ih
      exact ⟨_,step W O x y hy v f⟩
    | hz => exact ⟨0,by simp⟩
    | ha _ _ h k =>
      obtain ⟨x,hx⟩ := h
      obtain ⟨y,hy⟩ := k
      exact ⟨x+y,by simp only [Submodule.coe_add,map_add,hx,hy]⟩
    | hs c _ h =>
      obtain ⟨x,hx⟩ := h
      exact ⟨c • x,by simp only [Submodule.coe_smul_of_tower,map_smul,hx]⟩
  choose A hA using h
  exact ⟨{ toFun := A
           map_add' := fun x y => ev_inj (by simp only [map_add,← hA,Submodule.coe_add])
           map_smul' := fun c x => ev_inj (by simp only [RingHom.id_apply,map_smul,← hA,Submodule.coe_smul_of_tower]) },hA⟩

end
end TargetReconstruction.Algebra
