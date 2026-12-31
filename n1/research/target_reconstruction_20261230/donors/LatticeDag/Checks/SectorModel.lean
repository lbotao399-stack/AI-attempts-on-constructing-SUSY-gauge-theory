import LatticeDag.SectorNodes

/-! A small model for the leaves of `SectorNodes.lean`: two sectors, energy zero. It tests quantifiers and null sets, no analysis. -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology LineDeriv

open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap

namespace LatticeDag.Sectors.Model

/-! ### Integrals of test functions -/

theorem det_lorentz (A : SL2) : |LinearMap.det (lorentz A)| = 1 := by
  let b : Module.Basis (Fin 4) ℝ E4 := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  let M := LinearMap.toMatrix b b (lorentz A)
  let e : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i => if i = 0 then 1 else -1
  have hM (i j) : M i j = lorentz A (EuclideanSpace.single j 1) i := by
    simp [M, b, LinearMap.toMatrix_apply]
  have q (i j) : M 0 i * M 0 j - M 1 i * M 1 j - M 2 i * M 2 j - M 3 i * M 3 j = e i j := by
    have := Lorentz.mdot_lorentz A (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [Lorentz.mdot, Fin.sum_univ_three] at this
    simp only [hM]
    refine Eq.trans ?_ (this.trans ?_)
    · change _ = _ - (_ + _ + _)
      rw [sub_sub, sub_sub, ← add_assoc]
      rfl
    · simp only [PiLp.single_apply, e, Matrix.diagonal_apply]
      fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff]
  have k : M.transpose * e * M = e := by
    ext i j
    rw [← q i j, Matrix.mul_apply, Fin.sum_univ_four]
    simp only [e, Matrix.mul_diagonal, Matrix.transpose_apply]
    rw [if_pos trivial, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    ring
  have d := congrArg Matrix.det k
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at d
  have de : e.det ≠ 0 := by
    rw [Matrix.det_diagonal, Fin.prod_univ_four, if_pos rfl, if_neg (by decide), if_neg (by decide), if_neg (by decide)]
    norm_num
  have : M.det * M.det = 1 := by
    have : e.det * (M.det * M.det - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    exacts [absurd h de, by linarith]
  rw [← LinearMap.det_toMatrix b]
  rcases mul_self_eq_one_iff.mp this with h | h <;> simp [M] at h <;> simp [h]

end LatticeDag.Sectors.Model
