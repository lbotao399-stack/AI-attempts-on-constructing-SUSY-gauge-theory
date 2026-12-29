import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A norm inequality for the two-point column orthogonal to
the uncut exterior vector, derived from the creation relations. -/

namespace ExteriorRead
open scoped InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- A creation operator relative to ξ. The last identity is the
mixed anti-commutator on the same finite Hilbert space. -/
structure Creator (ξ : E) where
  A : E →ₗ[ℂ] E
  B : E →ₗ[ℂ] E
  weight : ℝ
  adj : ∀ v w, ⟪A v, w⟫_ℂ = ⟪v, B w⟫_ℂ
  vacuum : B ξ = 0
  car : ∀ v, B (A v) + A (B v) = (weight : ℂ) • v

variable {ξ : E}

theorem creator_square (U : Creator ξ) (v : E) :
    ‖U.A v‖ ^ 2 + ‖U.B v‖ ^ 2 = U.weight * ‖v‖ ^ 2 := by
  have h : ⟪U.A v, U.A v⟫_ℂ + ⟪U.B v, U.B v⟫_ℂ =
      (U.weight : ℂ) * ⟪v, v⟫_ℂ := by
    have hh : ⟪U.B v, U.B v⟫_ℂ = ⟪v, U.A (U.B v)⟫_ℂ := by
      rw [← inner_conj_symm, ← U.adj (U.B v) v, inner_conj_symm]
    rw [hh, U.adj, ← inner_add_right, U.car, inner_smul_right]
  have r := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_ofReal_mul] at r
  change RCLike.re ⟪U.A v, U.A v⟫_ℂ + RCLike.re ⟪U.B v, U.B v⟫_ℂ =
    U.weight * RCLike.re ⟪v, v⟫_ℂ at r
  simpa only [inner_self_eq_norm_sq] using r

theorem creator_vacuum (U : Creator ξ) : ‖U.A ξ‖ ^ 2 = U.weight * ‖ξ‖ ^ 2 := by
  simpa only [U.vacuum, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero] using creator_square U ξ

theorem creator_bound (U : Creator ξ) (v : E) :
    ‖ξ‖ * ‖U.A v‖ ≤ ‖U.A ξ‖ * ‖v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, creator_vacuum, mul_comm U.weight, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by nlinarith [creator_square U v]) (sq_nonneg _)

theorem creator_orthogonal (U : Creator ξ) (v : E) : ⟪U.A v, ξ⟫_ℂ = 0 := by
  rw [U.adj, U.vacuum, inner_zero_right]

/-- Before any absolute values, the unfiltered component is scalar.
The spectator reading may kill this component or pay its small charge class. -/
theorem read_double (U : Creator ξ) (v : E) (b : ℂ)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] (P : E →ₗ[ℂ] F) (hp : ∀ t, ‖P t‖ ≤ ‖t‖) :
    ‖ξ‖ * ‖P (U.A v + b • ξ)‖ ≤
      ‖U.A ξ‖ * ‖v‖ + ‖ξ‖ * (‖b‖ * ‖P ξ‖) := by
  rw [map_add, map_smul]
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg ξ)).trans
  rw [mul_add, norm_smul]
  apply add_le_add <;> try exact le_rfl
  exact (mul_le_mul_of_nonneg_left (hp _) (norm_nonneg _)).trans (creator_bound U v)

end ExteriorRead

#print axioms ExteriorRead.Creator
#print axioms ExteriorRead.creator_square
#print axioms ExteriorRead.creator_vacuum
#print axioms ExteriorRead.creator_bound
#print axioms ExteriorRead.creator_orthogonal
#print axioms ExteriorRead.read_double
