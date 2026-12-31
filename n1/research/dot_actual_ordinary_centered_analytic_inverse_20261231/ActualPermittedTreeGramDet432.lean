import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Isolated determinant arithmetic for actual permitted tree
coordinates. The integer change and its inverse are generated
by ActualPermittedTreeGaugeMap432, not arbitrary real fits.
The actual row equality and actual identity-completed mask
registration must be supplied by the physical client. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

def actualTreeRealMatrix432 (U : Matrix ι ι ℤ) : Matrix ι ι ℝ :=
  U.map (Int.castRingHom ℝ)

theorem actualTreeUnimodularSquare432 (U V : Matrix ι ι ℤ)
    (hUV : U * V = 1) :
    (det (actualTreeRealMatrix432 U)) ^ 2 = 1 := by
  have h : det U * det V = 1 := by rw [←det_mul, hUV, det_one]
  have ha : (det U).natAbs * (det V).natAbs = 1 := by
    rw [←Int.natAbs_mul, h]; rfl
  have hu : (det U).natAbs = 1 := Nat.eq_one_of_dvd_one ⟨_,ha.symm⟩
  have hs : (det U)^2 = (1:ℤ)^2 :=
    Int.natAbs_eq_iff_sq_eq.mp (by simpa using hu)
  have hcast : det (actualTreeRealMatrix432 U) = ((U.det : ℤ) : ℝ) := by
    unfold actualTreeRealMatrix432
    exact (Int.cast_det U).symm
  rw [hcast]
  exact_mod_cast (by simpa using hs : (det U)^2 = (1:ℤ))

theorem actualTreeActiveGramDet432 (U V : Matrix ι ι ℤ)
    (hUV : U * V = 1)
    (L_T L_S : Matrix κ ι ℝ)
    (hL : L_T = L_S * actualTreeRealMatrix432 U) :
    det (L_T.transpose * L_T) = det (L_S.transpose * L_S) := by
  rw [hL, transpose_mul]
  have he : ((actualTreeRealMatrix432 U).transpose * L_S.transpose) *
      (L_S * actualTreeRealMatrix432 U) =
      (actualTreeRealMatrix432 U).transpose *
        (L_S.transpose * L_S) * actualTreeRealMatrix432 U := by
    simp only [Matrix.mul_assoc]
  rw [he, det_mul, det_mul, det_transpose]
  have h := actualTreeUnimodularSquare432 U V hUV
  calc
    det (actualTreeRealMatrix432 U) *
        det (L_S.transpose * L_S) * det (actualTreeRealMatrix432 U) =
      det (L_S.transpose * L_S) * (det (actualTreeRealMatrix432 U)) ^ 2 := by ring
    _ = det (L_S.transpose * L_S) := by rw [h, mul_one]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualTreeUnimodularSquare432
#print axioms Step17Source.Occupied.Marked.actualTreeActiveGramDet432
