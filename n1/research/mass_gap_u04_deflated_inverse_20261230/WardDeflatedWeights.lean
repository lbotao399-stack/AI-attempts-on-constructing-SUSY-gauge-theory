import XuGap.WardDeflatedThreshold
import XuGap.WardDefectFloor
import XuGap.WardDefectScale

/-!
# The diagonal budget of any orthogonal projection in the spectral frame
-/

noncomputable section
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardDeflated

variable {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ)

def turn (P : Matrix I I ℂ) := (frame A)ᴴ * P * frame A

def diagLoss (P : Matrix I I ℂ) (i : I) := 1 - (turn A P i i).re

theorem turn_star {P : Matrix I I ℂ} (hp : Pᴴ = P) :
    (turn A P)ᴴ = turn A P := by
  rw [turn,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hp,
    Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

theorem turn_sq {P : Matrix I I ℂ} (hp : P * P = P) :
    turn A P * turn A P = turn A P := by
  rw [turn,Matrix.mul_assoc _ (frame A),← Matrix.mul_assoc (frame A),
    ← Matrix.mul_assoc (frame A),frame_onto,Matrix.one_mul,
    ← Matrix.mul_assoc,Matrix.mul_assoc _ P P,hp]

theorem turn_trace (P : Matrix I I ℂ) : (turn A P).trace = P.trace := by
  rw [turn,Matrix.trace_mul_cycle,frame_onto,Matrix.one_mul]

theorem projection_slot {P : Matrix I I ℂ} (hs : Pᴴ = P) (hp : P * P = P)
    (i : I) : 0 ≤ (P i i).re ∧ (P i i).re ≤ 1 := by
  have h := slot_square P i
  rw [hs,hp] at h
  have he : ((1-P)ᴴ * (1-P)) = 1-P := by
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hs,Matrix.sub_mul,
      Matrix.one_mul,Matrix.mul_sub,Matrix.mul_one,hp,sub_self,sub_zero]
  have g := slot_square (1-P) i
  rw [he,Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re] at g
  exact ⟨h,sub_nonneg.mp g⟩

theorem fits_diag {P : Matrix I I ℂ} {k : ℕ} (hs : Pᴴ = P) (hp : P * P = P)
    (hr : Fintype.card I - (P.trace.re) ≤ (k:ℝ)) : Fits (diagLoss A P) k := by
  have h := projection_slot (turn_star A hs) (turn_sq A hp)
  refine ⟨fun i => sub_nonneg.mpr (h i).2,
    fun i => sub_le_self _ (h i).1,?_⟩
  rw [← turn_trace A P,Matrix.trace,Complex.re_sum] at hr
  simpa only [diagLoss,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,mul_one,Matrix.diag_apply] using hr

#print axioms XuGap.WardDeflated.turn
#print axioms XuGap.WardDeflated.diagLoss
#print axioms XuGap.WardDeflated.turn_star
#print axioms XuGap.WardDeflated.turn_sq
#print axioms XuGap.WardDeflated.turn_trace
#print axioms XuGap.WardDeflated.projection_slot
#print axioms XuGap.WardDeflated.fits_diag

end XuGap.WardDeflated
