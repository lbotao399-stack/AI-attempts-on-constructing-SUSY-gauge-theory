import OsConeClaim

/-!
# Backward invariance of a closed subspace for an injective self-adjoint map
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate NNReal
open GoT
namespace OsReflection
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {P : ℝ≥0 → H →L[ℂ] H}

theorem stable_orthogonal {A : H →L[ℂ] H} (a : A.adjoint = A) (K : Submodule ℂ H)
    (m : ∀ x ∈ K, A x ∈ K) : ∀ x ∈ Kᗮ, A x ∈ Kᗮ := by
  intro x hx
  apply (K.mem_orthogonal _).mpr
  intro y hy
  rw [← a,ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.inner_right_of_mem_orthogonal (m y hy) hx

theorem backward_invariant {A : H →L[ℂ] H} (a : A.adjoint = A)
    (inj : Function.Injective A) (K : Submodule ℂ H) (m : ∀ x ∈ K, A x ∈ K)
    {x : H} (e : A x ∈ Kᗮᗮ) : x ∈ Kᗮᗮ := by
  have b := stable_orthogonal a K m
  have j := stable_orthogonal a Kᗮ b
  letI : CompleteSpace Kᗮ := K.isClosed_orthogonal.completeSpace_coe
  letI : Kᗮ.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace _
  obtain ⟨y,hy,z,hz,rfl⟩ := Kᗮ.exists_add_mem_mem_orthogonal x
  have p : A y ∈ Kᗮᗮ := by
    rw [map_add] at e
    exact (add_sub_cancel_right (A y) (A z)) ▸ Kᗮᗮ.sub_mem e (j z hz)
  have v : A y = 0 := inner_self_eq_zero.mp
    (Submodule.inner_right_of_mem_orthogonal (b y hy) p)
  have w := inj (v.trans (map_zero A).symm)
  rwa [w,zero_add]

theorem backward_heat (h : Heat P) (i : Function.Injective (P 1)) (K : Submodule ℂ H)
    (m : ∀ x ∈ K, P 1 x ∈ K) (v : H) (n : ℕ) (a : P n v ∈ Kᗮᗮ) :
    v ∈ Kᗮᗮ := by
  induction n with
  | zero => rwa [Nat.cast_zero,h.zero,ContinuousLinearMap.one_apply] at a
  | succ n ih =>
    rw [Nat.cast_succ,add_comm,h.add,ContinuousLinearMap.mul_apply] at a
    exact ih (backward_invariant (h.adjoint 1) i K m a)

#print axioms OsReflection.stable_orthogonal
#print axioms OsReflection.backward_invariant
#print axioms OsReflection.backward_heat
end OsReflection
