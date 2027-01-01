import IndexFour.Statements
import WilsonCompare.Distance
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Plaquette estimates for the four periodic Wilson frames -/

namespace IndexFour
noncomputable section
open scoped Matrix Kronecker Matrix.L2OpNorm
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1BlockShiftU01
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01

namespace FrameNorm

variable {C D : Type} [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]

local instance : CStarAlgebra (Matrix C C ℂ) where
  norm_mul_self_le := CStarRing.norm_mul_self_le

/-- The colour action on all spin components. -/
def spin : Matrix C C ℂ →⋆ₙₐ[ℂ] Matrix (Fin 4 × C) (Fin 4 × C) ℂ where
  toFun A := (1 : Matrix (Fin 4) (Fin 4) ℂ) ⊗ₖ A
  map_zero' := by simp
  map_add' _ _ := Matrix.kronecker_add _ _ _
  map_smul' _ _ := Matrix.kronecker_smul _ _ _
  map_mul' _ _ := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_star' _ := by rw [kron_star, star_one]

/-- The colour action on four copies. -/
def four : Matrix C C ℂ →⋆ₙₐ[ℂ] Matrix (C × Fin 4) (C × Fin 4) ℂ where
  toFun A := A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)
  map_zero' := by simp
  map_add' _ _ := Matrix.add_kronecker _ _ _
  map_smul' _ _ := Matrix.smul_kronecker _ _ _
  map_mul' _ _ := by rw [← Matrix.mul_kronecker_mul, one_mul]
  map_star' _ := by rw [kron_star, star_one]

/-- The trivial colours contribute a zero block to the difference of the two paths. -/
def pad : Matrix C C ℂ →⋆ₙₐ[ℂ] Matrix (C ⊕ Fin 5) (C ⊕ Fin 5) ℂ where
  toFun A := Matrix.fromBlocks A 0 0 0
  map_zero' := Matrix.fromBlocks_zero
  map_add' _ _ := by simp [Matrix.fromBlocks_add]
  map_smul' _ _ := by simp [Matrix.fromBlocks_smul]
  map_mul' _ _ := by simp [Matrix.fromBlocks_multiply]
  map_star' _ := by simp [Matrix.star_eq_conjTranspose, Matrix.fromBlocks_conjTranspose]

theorem pad_norm (A : Matrix C C ℂ) : ‖pad A‖ ≤ ‖A‖ :=
  NonUnitalStarAlgHom.norm_apply_le pad A

/-- A star homomorphism cannot increase the discrepancy of two products. -/
theorem products (f : Matrix C C ℂ →⋆ₙₐ[ℂ] Matrix D D ℂ) (A B P Q : Matrix C C ℂ) :
    ‖f A * f B - f P * f Q‖ ≤ ‖A * B - P * Q‖ := by
  rw [← map_mul, ← map_mul, ← map_sub]
  exact NonUnitalStarAlgHom.norm_apply_le f _

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Commuting site permutations put both paths over the same block shift. -/
theorem comm_of_blocks (S : Sites X) (h : Colour X C) {r : ℝ} (hr : 0 ≤ r)
    (bound : ∀ x μ ν, ‖(h x μ).1 * (h (S.step μ x) ν).1 - (h x ν).1 * (h (S.step ν x) μ).1‖ ≤ r) :
    Comm (frame S h) r := by
  intro μ ν _
  have perm : (S.step μ).trans (S.step ν) = (S.step ν).trans (S.step μ) := Equiv.ext (S.comm ν μ)
  change ‖hop S h μ * hop S h ν - hop S h ν * hop S h μ‖ ≤ r
  simp only [hop, blockShift_mul, perm, blockShift_sub]
  apply blockShift_norm_le _ _ _ hr
  intro x
  exact (products spin (h x μ).1 (h (S.step μ x) ν).1 (h x ν).1 (h (S.step ν x) μ).1).trans (bound x μ ν)

omit [Fintype X] [DecidableEq X] in
/-- Transfer the fundamental defect to the adjoint representation. -/
theorem adj_bound (S : Sites X) (U : Links X) (d : Defect S U (1/480)) (x : X) (μ ν : Fin 4) :
    ‖(adj U x μ).1 * (adj U (S.step μ x) ν).1 - (adj U x ν).1 * (adj U (S.step ν x) μ).1‖ ≤ (1/48 : ℝ) := by
  have h := WilsonCompare.distance (U (x, μ) * U (S.step μ x, ν)) (U (x, ν) * U (S.step ν x, μ))
  simp only [adjoint_mul, fund_mul] at h
  exact h.trans ((mul_le_mul_of_nonneg_left (d x μ ν) (by norm_num : (0 : ℝ) ≤ 2)).trans (by norm_num))

end FrameNorm

open FrameNorm in
/-- A fundamental defect of at most 1/480 suffices for all four comparisons. -/
theorem frameComm : FrameComm := by
  intro X _ _ S U d
  have f : Defect S U (1/48) := fun x μ ν => (d x μ ν).trans (by norm_num)
  have a := adj_bound S U d
  refine ⟨comm_of_blocks S _ (by norm_num) f, comm_of_blocks S _ (by norm_num) ?_,
    comm_of_blocks S _ (by norm_num) a, comm_of_blocks S _ (by norm_num) ?_⟩
  · intro x μ ν
    let h := fund U
    exact (products four (h x μ).1 (h (S.step μ x) ν).1 (h x ν).1 (h (S.step ν x) μ).1).trans (f x μ ν)
  · intro x μ ν
    simp [target, plus, trivial, Matrix.fromBlocks_multiply, sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
    apply (pad_norm _).trans
    simpa [sub_eq_add_neg] using a x μ ν

end
end IndexFour

example : IndexFour.FrameComm := IndexFour.frameComm
#print axioms IndexFour.frameComm
