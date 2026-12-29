import VacuumRank.Condition

/-! Projection formulas with the native unweighted coordinate norms. -/

namespace VacuumRank
open Module Matrix
open scoped InnerProductSpace

variable {α β : Type} [Fintype α] [Fintype β]

omit [Fintype α] in
theorem rank_plus (X Y : Matrix α β ℂ) : (X+Y).rank ≤ X.rank + Y.rank := by
  let U := LinearMap.range X.mulVecLin
  let V := LinearMap.range Y.mulVecLin
  have h : LinearMap.range (X+Y).mulVecLin ≤ U ⊔ V := by
    rw [Matrix.mulVecLin_add]
    rintro _ ⟨x, rfl⟩
    exact Submodule.mem_sup.mpr ⟨_, ⟨x,rfl⟩, _, ⟨x,rfl⟩, rfl⟩
  exact (Submodule.finrank_mono h).trans
    ((Nat.le_add_right _ _).trans_eq (Submodule.finrank_sup_add_finrank_inf_eq U V))

variable [DecidableEq β]

theorem image_size (A : Matrix α β ℂ) :
    finrank ℂ (LinearMap.range (Matrix.toEuclideanLin A)) = A.rank := by
  rw [Matrix.toEuclideanLin_eq_toLin, Matrix.rank_eq_finrank_range_toLin A
    (PiLp.basisFun 2 ℂ α) (PiLp.basisFun 2 ℂ β)]

omit [Fintype α] in
theorem entry (A : Matrix α β ℂ) (j : β) (i : α) :
    Matrix.toEuclideanLin A (EuclideanSpace.single j 1) i = A i j := by
  rw [Matrix.toEuclideanLin_apply]
  change (A *ᵥ (Pi.single j 1)) i = _
  rw [Matrix.mulVec_single_one]
  rfl

variable [DecidableEq α]

/-- A single orthogonal complement kills an arbitrary rectangular
correction, its codimension bounded by the rank of that correction. -/
theorem remove_columns (A : Matrix α β ℂ) :
    ∃ P : Matrix α α ℂ, P * A = 0 ∧ (1-P).rank ≤ A.rank ∧ ∀ i j, ‖P i j‖ ≤ 1 := by
  let U := LinearMap.range (Matrix.toEuclideanLin A)
  let B := U.subtype.comp U.orthogonalProjection.toLinearMap
  let P : Matrix α α ℂ := Matrix.toEuclideanLin.symm (LinearMap.id - B)
  have hp : Matrix.toEuclideanLin P = LinearMap.id - B :=
    LinearEquiv.apply_symm_apply _ _
  have hm : Matrix.toEuclideanLin (P * A) =
      (Matrix.toEuclideanLin P).comp (Matrix.toEuclideanLin A) := by
    simp only [Matrix.toEuclideanLin_eq_toLin]
    rw [Matrix.toLin_mul _ (PiLp.basisFun 2 ℂ α)]
  refine ⟨P, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [hm, hp, map_zero]
    apply LinearMap.ext
    intro x
    change Matrix.toEuclideanLin A x -
      (U.orthogonalProjection (Matrix.toEuclideanLin A x) : EuclideanSpace ℂ α) = 0
    rw [Submodule.orthogonalProjection_eq_self_iff.mpr
      (show Matrix.toEuclideanLin A x ∈ U from ⟨x, rfl⟩), sub_self]
  · have ho : Matrix.toEuclideanLin (1 : Matrix α α ℂ) = LinearMap.id := by
      rw [Matrix.toEuclideanLin_eq_toLin, Matrix.toLin_one]
    rw [← image_size, map_sub, hp, ho, sub_sub_cancel, ← image_size A]
    apply Submodule.finrank_mono
    rintro _ ⟨x, rfl⟩
    exact (U.orthogonalProjection x).property
  · intro i j
    rw [← entry P j i, hp]
    let e : EuclideanSpace ℂ α := EuclideanSpace.single j 1
    let v : EuclideanSpace ℂ α := U.orthogonalProjection e
    have he : ‖EuclideanSpace.single j (1:ℂ)‖ * ‖EuclideanSpace.single j (1:ℂ)‖ =
        ‖e-v‖ * ‖e-v‖ + ‖v‖ * ‖v‖ := U.orthogonalProjectionFn_norm_sq e
    rw [EuclideanSpace.norm_single, norm_one] at he
    refine (PiLp.norm_apply_le _ _).trans ?_
    change ‖e-v‖ ≤ 1
    nlinarith [sq_nonneg ‖v‖]

end VacuumRank

#print axioms VacuumRank.rank_plus
#print axioms VacuumRank.image_size
#print axioms VacuumRank.entry
#print axioms VacuumRank.remove_columns
