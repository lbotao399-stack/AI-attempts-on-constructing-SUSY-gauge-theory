import TargetReconstruction.Root.AlgebraMomentum
import TargetReconstruction.Root.AlgebraBracket

namespace TargetReconstruction.Algebra
open Complex MeasureTheory Filter Paper
open scoped Topology SchwartzMap InnerProductSpace ComplexConjugate
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {T : Theory V}

variable {j : (Field → ℂ) →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V}
  {z y w : ℂ} {Q Qstar : Fin 2 → T.domain →ₗ[ℂ] T.H}

/-- The mixed label variation gives precisely the field term in the momentum derivation. -/
theorem mixed_step (W : Wightman o T) (F : FieldLaws T j δ δstar z y w)
    (α β : Fin 2) (v : V) (f : Test) (x r : Core T) (hr : total W α β x = ev T r) :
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
  have hm := LinearMap.congr_fun (F.algebra α β v f (fun μ => grad (dir μ) f) (fun _ _ => rfl)) x.val
  change _ = _ + ⟪ev T u, (↑((T.field (δ α (δstar β v)) f +
    T.field (δstar β (δ α v)) f) x.val) : T.H)⟫_ℂ
  rw [hm]
  simp only [h,LinearMap.smul_apply,LinearMap.sum_apply,Submodule.coe_smul_of_tower,
    Submodule.coe_sum,inner_smul_right,inner_sum,mul_add,Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro μ _
  ring

/-- The pure label variation gives the field identity for the zero operator. -/
theorem pure_step (F : FieldLaws T j δ δstar z y w)
    (α β : Fin 2) (v : V) (f : Test) (x r : Core T) (hr : (0 : T.H) = ev T r) :
    (0 : T.H) = ev T (phi T v f r +
      (phi T (δ α (δ β v)) f x + phi T (δ β (δ α v)) f x)) := by
  have h : r = 0 := ev_inj (by rw [← hr,map_zero])
  rw [h,map_zero,zero_add]
  change (0 : T.H) = (↑((T.field (δ α (δ β v)) f +
    T.field (δ β (δ α v)) f) x.val) : T.H)
  rw [F.algebra_zero]
  rfl

/-- The adjoint identity also holds with the charges interchanged. -/
theorem swap (D : Charges o T j δ δstar z y Q Qstar) (β : Fin 2) (x r : Core T) :
    ⟪Q β x.val,ev T r⟫_ℂ = ⟪ev T x,Qstar β r.val⟫_ℂ := by
  change ⟪Q β x.val,(r.val:T.H)⟫_ℂ = ⟪(x.val:T.H),Qstar β r.val⟫_ℂ
  simpa only [inner_conj_symm] using
    congrArg (conj : ℂ → ℂ) (D.adjoint β _ r.property _ x.property).symm

/-- The mixed charge bracket has the matrix elements of the total momentum. -/
theorem mixed (W : Wightman o T) (U : T.Unique) (F : FieldLaws T j δ δstar z y w)
    (D : Charges o T j δ δstar z y Q Qstar) (α β : Fin 2) (u x : Core T) :
    ⟪Qstar α u.val,Qstar β x.val⟫_ℂ + ⟪Q β u.val,Q α x.val⟫_ℂ =
      2 * ∑ μ, sigma μ α β * ⟪ev T u,T.momentum μ (ev T x)⟫_ℂ := by
  obtain ⟨A,hA,a⟩ := action W (odd_pair W U D α).1
  obtain ⟨B,hB,b⟩ := action W (odd_pair W U D β).2
  have e : ⟪Qstar α u.val,ev T (B x)⟫_ℂ = ⟪ev T u,Q α (B x).val⟫_ℂ :=
    D.adjoint α _ u.property _ (B x).property
  rw [hB x,hA x,e,swap D β u (A x),hA,hB,← total_inner W,
    identify a b _ (total_zero W α β) (mixed_step W F α β),map_add,inner_add_right]

/-- The pure charge bracket has zero matrix elements. -/
theorem pure (W : Wightman o T) (U : T.Unique) (F : FieldLaws T j δ δstar z y w)
    (D : Charges o T j δ δstar z y Q Qstar) (α β : Fin 2) (u x : Core T) :
    ⟪Qstar α u.val,Q β x.val⟫_ℂ + ⟪Qstar β u.val,Q α x.val⟫_ℂ = 0 := by
  obtain ⟨A,hA,a⟩ := action W (odd_pair W U D α).1
  obtain ⟨B,hB,b⟩ := action W (odd_pair W U D β).1
  have e (γ : Fin 2) (r : Core T) :
      ⟪Qstar γ u.val,ev T r⟫_ℂ = ⟪ev T u,Q γ r.val⟫_ℂ :=
    D.adjoint γ _ u.property _ r.property
  have h := identify a b 0 rfl (pure_step F α β) x
  rw [hB x,hA x,e,e,hA (B x),hB (A x),← inner_add_right,← map_add,← h,
    LinearMap.zero_apply,inner_zero_right]

end
end TargetReconstruction.Algebra

namespace TargetReconstruction

/-- Covariant charges with the given label variations obey the supersymmetry algebra on words. -/
theorem algebraNode : AlgebraNode := by
  intro V _ _ o j δ δstar z y w T Q Qstar W U F D
  refine ⟨?_,?_,?_⟩
  · intro α Ω hΩ
    have h : Ω = (Algebra.vac W).val := Subtype.ext hΩ
    rw [h]
    exact Algebra.vacuum W U D α
  · intro α β ψ hψ χ hχ
    exact Algebra.mixed W U F D α β ⟨ψ,hψ⟩ ⟨χ,hχ⟩
  · intro α β ψ hψ χ hχ
    exact Algebra.pure W U F D α β ⟨ψ,hψ⟩ ⟨χ,hχ⟩

end TargetReconstruction
