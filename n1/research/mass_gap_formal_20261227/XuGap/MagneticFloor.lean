import XuGap.MagneticWinding
import XuGap.PolarEnergy

/-!
# A uniform inverse estimate at the flat magnetic point

The squared inverse norm is at most seven times the squared period.
All four spin components and all three colours are retained.
-/

noncomputable section
open Matrix
open scoped Matrix.L2OpNorm
namespace XuGap

variable {n : ℕ} [NeZero n]

local notation "opM" => (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n))

theorem windingLoss_grad (v : SpinSpace (FullSlot n)) (i : Fin 4) :
    ‖opM (windingLoss n i) v‖ ^ 2 ≤
      (n : ℝ)^2 * ‖opM (1 - magneticShift (magneticBox n) i) v‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (unitary_period_grad (magneticShift_unitary (magneticBox n) i) v n) 2

theorem magneticFlat_floor (v : SpinSpace (FullSlot n)) :
    ‖v‖ ^ 2 ≤ 7 * (n : ℝ)^2 * ‖opM (magneticOverlap (magneticBox n)) v‖ ^ 2 := by
  have hg := (magneticWinding v).trans (add_le_add (windingLoss_grad v 0) (windingLoss_grad v 1))
  rw [← mul_add] at hg
  have he := (magneticFrame (magneticBox n)).flat_grad_pair v magneticFlat_kernel_gap
  have hx := hg.trans (mul_le_mul_of_nonneg_left he (sq_nonneg (n : ℝ)))
  unfold magneticOverlap
  linarith only [hx]

theorem magneticFlat_det (n : ℕ) [NeZero n] :
    (magneticOverlap (magneticBox n)).det ≠ 0 := by
  intro h
  obtain ⟨v,hv,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let w : SpinSpace (FullSlot n) := (EuclideanSpace.equiv _ ℂ).symm v
  have hw : (toEuclideanCLM (𝕜 := ℂ) (n := FullSlot n)) (magneticOverlap (magneticBox n)) w = 0 :=
    congrArg (EuclideanSpace.equiv (FullSlot n) ℂ).symm hz
  have hn : w ≠ 0 := by
    intro he
    have he' : (EuclideanSpace.equiv _ ℂ) w = 0 := by rw [he, map_zero]
    exact hv he'
  have hpos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hn)
  have hu := magneticFlat_floor w
  rw [hw, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at hu
  exact (not_le.mpr hpos) hu

end XuGap

#print axioms XuGap.windingLoss_grad
#print axioms XuGap.magneticFlat_floor
#print axioms XuGap.magneticFlat_det
