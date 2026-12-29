import ResidualLaw.SeaInnerLimit
import XuGap.PfaffianCriterion

/-! Nonvanishing of the ordered low Pfaffian gives a right inverse
into the low range. An observer misses directions that remain
independent after reading the very rows in the source. -/
noncomputable section
open scoped Matrix BigOperators
open Matrix Module Finset MeasureTheory Filter Topology
namespace XuGap
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied PositiveHistory
set_option maxHeartbeats 3000000
set_option maxRecDepth 5200

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ}
    (X : Matrix (Fin n) I ℂ) (E K : Matrix I I ℂ)

omit [DecidableEq I] in
theorem visible_inverse [NeZero n] (sk : Skew (X * E * K * Xᵀ))
    (hp : pfaffianOrdered n (X * E * K * Xᵀ) ≠ 0) :
    ∃ T : Matrix I (Fin n) ℂ, X * T = 1 ∧
      LinearMap.range T.mulVecLin ≤ LinearMap.range E.mulVecLin := by
  let A := X * E * K * Xᵀ
  have h : IsUnit A := pfaffian_invertible _ sk hp
  let Y := K * Xᵀ * A⁻¹
  refine ⟨E*Y,?_,?_⟩
  · calc
      X * (E * Y) = A * A⁻¹ := by unfold Y A; simp only [Matrix.mul_assoc]
      _ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp h)
  · rw [Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _

def visible_rank (B : Matrix J I ℂ) : ℕ :=
  finrank ℂ (Submodule.map X.mulVecLin
    (LinearMap.range E.mulVecLin ⊓ LinearMap.ker B.mulVecLin))

omit [DecidableEq I] [Fintype J] in
theorem visible_of_right (B : Matrix J I ℂ)
    (T : Matrix I (Fin n) ℂ) (xt : X*T = 1)
    (et : LinearMap.range T.mulVecLin ≤ LinearMap.range E.mulVecLin) :
    n ≤ B.rank + visible_rank X E B := by
  have le : LinearMap.ker (B*T).mulVecLin ≤ Submodule.map X.mulVecLin
      (LinearMap.range E.mulVecLin ⊓ LinearMap.ker B.mulVecLin) := by
    intro y hy
    refine ⟨T *ᵥ y,⟨et ⟨y,rfl⟩,?_⟩,?_⟩
    · change B *ᵥ T *ᵥ y = 0
      rw [Matrix.mulVec_mulVec]
      exact hy
    · rw [Matrix.mulVecLin_apply,Matrix.mulVec_mulVec,xt,Matrix.one_mulVec]
  have e := LinearMap.finrank_range_add_finrank_ker (B*T).mulVecLin
  rw [Module.finrank_pi,Fintype.card_fin] at e
  refine e.symm.le.trans ?_
  exact Nat.add_le_add (Matrix.rank_mul_le_left B T) (Submodule.finrank_mono le)

omit [DecidableEq I] [Fintype J] in
theorem visible_implication [NeZero n] (B : Matrix J I ℂ)
    (sk : Skew (X * E * K * Xᵀ)) (hp : pfaffianOrdered n (X * E * K * Xᵀ) ≠ 0) :
    n ≤ B.rank + visible_rank X E B := by
  obtain ⟨T,xt,et⟩ := visible_inverse X E K sk hp
  exact visible_of_right X E B T xt et

omit [DecidableEq I] [Fintype J] in
theorem visible_hidden (B : Matrix J I ℂ) :
    visible_rank X E B ≤ finrank ℂ (LinearMap.range E.mulVecLin ⊓
      LinearMap.ker B.mulVecLin : Submodule ℂ (I → ℂ)) :=
  Submodule.finrank_map_le _ _

#print axioms XuGap.visible_inverse
#print axioms XuGap.visible_rank
#print axioms XuGap.visible_of_right
#print axioms XuGap.visible_implication
#print axioms XuGap.visible_hidden
end XuGap
