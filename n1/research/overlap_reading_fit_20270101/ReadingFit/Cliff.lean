import ReadingFit.Pole
import XuGap.ActualU1WilsonFrameU01

/-! The real Clifford frame for the free band, using the same donor matrices as the original regulator. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open Real
open scoped ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
namespace ReadingFit

abbrev SpinMat := Matrix (Fin 4) (Fin 4) ℂ

def vertex (μ : Fin 4) : SpinMat := Complex.I • (gradingSpin * gammaSpin μ)

theorem vertex_star (μ : Fin 4) : star (vertex μ) = vertex μ := by
  rw [vertex,star_smul,star_mul,gamma_star,grading_star,Complex.star_def,
    Complex.conj_I,grading_gamma,neg_smul,smul_neg]

theorem vertex_grade (μ : Fin 4) :
    vertex μ * gradingSpin = -(gradingSpin * vertex μ) := by
  rw [vertex,smul_mul_assoc,mul_smul_comm,← mul_assoc (gradingSpin) (gradingSpin),
    grading_gamma,neg_mul,mul_assoc,grading_sq,mul_one,one_mul,smul_neg]

theorem vertex_mul (μ ν : Fin 4) :
    vertex μ * vertex ν = gammaSpin μ * gammaSpin ν := by
  rw [vertex,vertex,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.I_mul_I,
    ← mul_assoc (gradingSpin * gammaSpin μ),grading_gamma,neg_mul,
    mul_assoc (gammaSpin μ),grading_sq,mul_one,neg_mul,neg_one_smul,neg_neg]

theorem vertex_sq (μ : Fin 4) : vertex μ * vertex μ = 1 := by
  rw [vertex_mul,gamma_sq]

theorem vertex_cross (μ ν : Fin 4) (e : μ ≠ ν) :
    vertex μ * vertex ν = -(vertex ν * vertex μ) := by
  rw [vertex_mul,vertex_mul,gamma_cliff μ ν e]

end ReadingFit

#print axioms ReadingFit.vertex_star
#print axioms ReadingFit.vertex_grade
#print axioms ReadingFit.vertex_mul
#print axioms ReadingFit.vertex_sq
#print axioms ReadingFit.vertex_cross
