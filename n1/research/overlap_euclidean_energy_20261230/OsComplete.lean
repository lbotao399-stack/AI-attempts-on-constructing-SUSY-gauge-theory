import OsClaim

/-!
# Completing a complex semidefinite form identifies its null vectors
-/
noncomputable section
open UniformSpace
open scoped InnerProductSpace ComplexConjugate
namespace OsReflection

theorem complete_form {V : Type} [AddCommGroup V] [Module ℂ V]
    (k : PreInnerProductSpace.Core ℂ V) {P : Prop}
    (f : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] (q : V →ₗ[ℂ] H), DenseRange q →
        (∀ a b, ⟪q a,q b⟫_ℂ = k.inner a b) → P) : P := by
  letI : PreInnerProductSpace.Core ℂ V := k
  letI : SeminormedAddCommGroup V :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  letI : InnerProductSpace ℂ V := {
    toNormedSpace := InnerProductSpace.Core.toSeminormedSpace (𝕜 := ℂ)
    toInner := k.toInner
    norm_sq_eq_re_inner a := Real.sq_sqrt (k.re_inner_nonneg a)
    conj_inner_symm := k.conj_inner_symm
    add_left := k.add_left
    smul_left := k.smul_left }
  exact f (Completion V)
    (Completion.toComplₗᵢ : V →ₗᵢ[ℂ] Completion V).toLinearMap
    Completion.denseRange_coe (fun a b => Completion.inner_coe a b)

#print axioms OsReflection.complete_form
end OsReflection
