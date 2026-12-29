import VacuumRank.Compression

/-! Matrix form of the projection calculation in ObserverRank/ObserverDiagonal
on main at ba64a1944. Here we use matrix rank directly and the error
need only admit a measurable majorant after the two projections. -/

namespace VacuumRank
open Matrix Module Finset
open scoped InnerProductSpace

variable {α : Type} [Fintype α]
local notation "H" => EuclideanSpace ℂ α

theorem budget (S : Submodule ℂ H) :
    (∑ i, ‖S.orthogonalProjection (EuclideanSpace.basisFun α ℂ i)‖ ^ 2) =
      (finrank ℂ S : ℝ) := by
  let b := stdOrthonormalBasis ℂ S
  let e := EuclideanSpace.basisFun α ℂ
  have h (i : α) : ‖S.orthogonalProjection (e i)‖ ^ 2 =
      ∑ j, ‖⟪e i, (b j : H)⟫_ℂ‖ ^ 2 := by
    rw [← b.sum_sq_norm_inner]
    apply sum_congr rfl
    intro j _
    rw [S.inner_orthogonalProjection_eq_of_mem_left, norm_inner_symm]
  change (∑ i, ‖S.orthogonalProjection (e i)‖ ^ 2) = _
  simp_rw [h]
  rw [sum_comm]
  have ho (j) : ‖(b j : H)‖ = 1 := b.orthonormal.1 j
  simp only [e.sum_sq_norm_inner, ho, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one]

theorem column_inequality (S : Submodule ℂ H) (z w : H) (hw : w ∈ S)
    (i : α) {u : ℝ} (hu : 0 ≤ u) :
    2*u*(‖z i‖ - ‖z-w‖) ≤ ‖z‖^2 +
      u^2 * ‖S.orthogonalProjection (EuclideanSpace.basisFun α ℂ i)‖^2 := by
  let e := EuclideanSpace.basisFun α ℂ i
  let v : H := S.orthogonalProjection e
  have hn : ‖e-v‖ ≤ 1 := by
    have he : ‖e‖ = 1 := (EuclideanSpace.basisFun α ℂ).orthonormal.1 i
    have hh : ‖e‖*‖e‖ = ‖e-v‖*‖e-v‖ + ‖v‖*‖v‖ := S.orthogonalProjectionFn_norm_sq e
    rw [he] at hh
    nlinarith [sq_nonneg ‖v‖]
  have heq : z i = ⟪v,z⟫_ℂ + ⟪e-v,z-w⟫_ℂ := by
    have hz : ⟪e-v,w⟫_ℂ = 0 := Submodule.orthogonalProjection_inner_eq_zero e w hw
    rw [inner_sub_right, hz, sub_zero, inner_sub_left, add_sub_cancel]
    exact (EuclideanSpace.basisFun α ℂ).repr_apply_apply z i
  have h : ‖z i‖ - ‖z-w‖ ≤ ‖v‖*‖z‖ := by
    rw [heq, sub_le_iff_le_add]
    exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _)
      ((norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hn)))
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*u)).trans ?_
  change _ ≤ ‖z‖^2 + u^2 * ‖v‖^2
  nlinarith [sq_nonneg (‖z‖ - u*‖v‖)]

variable [DecidableEq α]

noncomputable def colVec (Z : Matrix α α ℂ) (i : α) : H :=
  toEuclideanLin Z (EuclideanSpace.single i 1)

noncomputable def mass (Z : Matrix α α ℂ) := ∑ i, ‖colVec Z i‖^2
noncomputable def loss (Z W : Matrix α α ℂ) := ∑ i, ‖colVec Z i - colVec W i‖

theorem mass_formula (Z : Matrix α α ℂ) :
    mass Z = ∑ i, ∑ j, ‖Z i j‖^2 := by
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [colVec, entry]

theorem trace_price (Z W : Matrix α α ℂ) {u : ℝ} (hu : 0 ≤ u) :
    2*u*(‖Z.trace‖ - loss Z W) ≤ mass Z + u^2 * W.rank := by
  let S := LinearMap.range (toEuclideanLin W)
  have h (i : α) : colVec W i ∈ S := ⟨_, rfl⟩
  have ht : ‖Z.trace‖ ≤ ∑ i, ‖colVec Z i i‖ := by
    simp only [colVec, entry, Matrix.trace, Matrix.diag_apply]
    exact norm_sum_le _ _
  refine (mul_le_mul_of_nonneg_left (sub_le_sub ht (le_refl (loss Z W)))
    (by positivity : 0 ≤ 2*u)).trans ?_
  rw [← image_size W, ← budget, mass, loss, ← Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => column_inequality S _ _ (h i) i hu

end VacuumRank

#print axioms VacuumRank.budget
#print axioms VacuumRank.column_inequality
#print axioms VacuumRank.colVec
#print axioms VacuumRank.mass
#print axioms VacuumRank.loss
#print axioms VacuumRank.mass_formula
#print axioms VacuumRank.trace_price
