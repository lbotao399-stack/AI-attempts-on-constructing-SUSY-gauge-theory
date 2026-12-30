import OsFactor

/-! Extend a norm-bounded map through a dense quotient, allowing zero rate. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate
namespace SlabFields
variable {V H : Type} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem extension (q f : V →ₗ[ℂ] H) (d : DenseRange q) {γ : ℝ} (g : 0 ≤ γ)
    (b : ∀ u, ‖f u‖ ≤ γ * ‖q u‖) : ∃ F : H →L[ℂ] H, ‖F‖ ≤ γ ∧ ∀ u, F (q u) = f u := by
  obtain ⟨L,r⟩ := OsReflection.descend q f (fun u h => norm_eq_zero.mp (le_antisymm
    ((b u).trans_eq (by rw [h,norm_zero,mul_zero])) (norm_nonneg _)))
  let M := LinearMap.range q
  have h (w : M) : ‖L w‖ ≤ γ * ‖w‖ := by
    obtain ⟨u,rfl⟩ := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict q) w
    rw [r]
    exact b u
  let A := L.mkContinuous γ h
  have t : DenseRange M.subtypeL := by
    intro y
    refine closure_mono ?_ (d y)
    rintro _ ⟨u,rfl⟩
    exact ⟨q.rangeRestrict u,rfl⟩
  have i : Isometry M.subtypeL := AddMonoidHomClass.isometry_of_norm _ (fun _ => rfl)
  let F := A.extend M.subtypeL t i.isUniformInducing
  have e (u) : F (q u) = f u :=
    (A.extend_eq M.subtypeL t i.isUniformInducing (q.rangeRestrict u)).trans (r u)
  refine ⟨F,ContinuousLinearMap.opNorm_le_bound _ g ?_,e⟩
  intro y
  exact d.induction_on (p := fun x => ‖F x‖ ≤ γ * ‖x‖) y
    (isClosed_le (by fun_prop) (by fun_prop)) (fun u => (congrArg norm (e u)).le.trans (b u))

omit [CompleteSpace H] in
theorem ext {q : V →ₗ[ℂ] H} (d : DenseRange q) {F G : H →L[ℂ] H}
    (e : ∀ u, F (q u) = G (q u)) : F = G := by
  apply ContinuousLinearMap.ext
  intro y
  exact d.induction_on (p := fun x => F x = G x) y (isClosed_eq F.continuous G.continuous) e

theorem transpose {q : V →ₗ[ℂ] H} {A D : Module.End ℂ V} {F : H →L[ℂ] H}
    (d : DenseRange q) (r : ∀ u v, ⟪q (A u),q v⟫_ℂ = ⟪q u,q (D v)⟫_ℂ)
    (e : ∀ u, F (q u) = q (A u)) (v : V) : F.adjoint (q v) = q (D v) := by
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact d.induction_on (p := fun x => ⟪F x,q v⟫_ℂ = ⟪x,q (D v)⟫_ℂ) y
    (isClosed_eq (by fun_prop) (by fun_prop)) (fun u => by simp only [e,r])

#print axioms SlabFields.extension
#print axioms SlabFields.ext
#print axioms SlabFields.transpose
end SlabFields
