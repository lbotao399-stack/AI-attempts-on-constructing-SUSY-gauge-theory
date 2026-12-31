import ChargeLimit.GapPositions
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! A single proper signed permutation takes a spatial
coordinate slice to a time slice and preserves separation. -/
noncomputable section
open Paper Filter Set
open scoped Topology
namespace ChargeLimit.Heat.Gaps
variable {n k : ℕ} {χ : Fin 3} {X Y : Tuple4 n} {u : Points n} {j : Slot n}

open Matrix

def turnMatrix (χ : Fin 3) : Matrix (Fin 4) (Fin 4) ℝ :=
  diagonal (fun μ => if μ = χ.castSucc then -1 else 1) *
    (Equiv.swap χ.castSucc 3).permMatrix ℝ

def turn (χ : Fin 3) (z : Space) : Space :=
  WithLp.toLp 2 ((turnMatrix χ).mulVec z.ofLp)

lemma turn_apply (χ : Fin 3) (z : Space) (μ : Fin 4) :
    turn χ z μ = (if μ = χ.castSucc then -1 else 1) * z (Equiv.swap χ.castSucc 3 μ) := by
  change (turnMatrix χ).mulVec z.ofLp μ = _
  rw [turnMatrix,← mulVec_mulVec,permMatrix_mulVec,mulVec_diagonal]
  rfl

lemma turn_time (χ : Fin 3) (z : Space) : turn χ z 3 = z χ.castSucc := by
  have h : (3:Fin 4) ≠ χ.castSucc := (Fin.castSucc_ne_last χ).symm
  rw [turn_apply,if_neg h,one_mul,Equiv.swap_apply_right]

lemma turn_det (χ : Fin 3) : (turnMatrix χ).det = 1 := by
  have h : χ.castSucc ≠ (3:Fin 4) := Fin.castSucc_ne_last χ
  rw [turnMatrix,det_mul,det_diagonal,det_permutation,Equiv.Perm.sign_swap h]
  simp

lemma turn_norm (χ : Fin 3) (z : Space) : ‖turn χ z‖ = ‖z‖ := by
  rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
  congr 1
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.swap χ.castSucc 3) (fun i => ‖z.ofLp i‖^2))
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [turn_apply]
  split <;> simp

lemma turn_injective (χ : Fin 3) : Function.Injective (turn χ) := by
  have h : Function.Injective (turnMatrix χ).mulVec := mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (by rw [turn_det]; exact isUnit_one))
  intro x y he
  have e : x.ofLp = y.ofLp := h (congrArg WithLp.ofLp he)
  exact congrArg (WithLp.toLp 2) e

end ChargeLimit.Heat.Gaps
