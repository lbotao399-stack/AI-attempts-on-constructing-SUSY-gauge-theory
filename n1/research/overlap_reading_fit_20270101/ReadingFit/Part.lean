import ReadingFit.Slash
import ReadingFit.Sphere

/-! The centered free projection squares to one quarter. The equality uses the finite alias law and extends to its removable value. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

def mid (a : ℝ) (v : Vector4) : SpinMat :=
  ((a:ℂ) - 1/2) • gradingSpin + slash v

theorem mid_adj (a : ℝ) (v : Vector4) : star (mid a v) = mid a v := by
  simp [mid,star_add,star_smul,grading_star,slash_adj]

theorem mid_square (a : ℝ) (v : Vector4) (e : a^2 + sq v = a) :
    mid a v * mid a v = (1/4:ℂ) • (1:SpinMat) := by
  have x : ((a:ℂ)-1/2)^2 + (sq v:ℂ) = 1/4 := by
    have y : (a:ℂ)^2 + (sq v:ℂ) = (a:ℂ) := by exact_mod_cast e
    rw [show (sq v:ℂ) = (a:ℂ) - (a:ℂ)^2 from eq_sub_of_add_eq' y]
    ring
  rw [mid,add_mul,mul_add,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,grading_sq,
    smul_mul_assoc,mul_smul_comm,slash_grade,smul_neg,slash_sq,← x,add_smul,pow_two]
  abel

def projector (a : ℝ) (v : Vector4) : SpinMat :=
  (1/2:ℂ) • (1:SpinMat) + mid a v

theorem projector_adj (a : ℝ) (v : Vector4) : star (projector a v) = projector a v := by
  simp [projector,star_add,star_smul,mid_adj]

theorem projector_square (a : ℝ) (v : Vector4) (h : a^2 + sq v = a) :
    projector a v * projector a v = projector a v := by
  rw [projector,add_mul,mul_add,mul_add,smul_mul_assoc,one_mul,smul_smul,
    smul_mul_assoc,one_mul,mul_smul_comm,mul_one,mid_square _ _ h]
  module

end ReadingFit

#print axioms ReadingFit.mid_adj
#print axioms ReadingFit.mid_square
#print axioms ReadingFit.projector_adj
#print axioms ReadingFit.projector_square
