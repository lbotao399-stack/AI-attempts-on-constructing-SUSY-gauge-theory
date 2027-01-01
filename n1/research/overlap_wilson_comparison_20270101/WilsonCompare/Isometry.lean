import WilsonCompare.Intertwine
import WilsonCompare.Reserve

/-! Conjugation by a rectangular unitary, without identifying the two slot types. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
namespace WilsonCompare

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {H : Matrix I I ℂ} {K : Matrix J J ℂ} {U : Matrix J I ℂ}

structure Iso (U : Matrix J I ℂ) : Prop where
  src : Uᴴ * U = 1
  dst : U * Uᴴ = 1

def carry (U : Matrix J I ℂ) (A : Matrix I I ℂ) := U * A * Uᴴ

theorem Iso.intertwines (p : Iso U) (A : Matrix I I ℂ) :
    carry U A * U = U * A := by
  rw [carry, Matrix.mul_assoc, p.src, Matrix.mul_one]

theorem Iso.one (p : Iso U) :
    carry U (1:Matrix I I ℂ) = 1 := by rw [carry,Matrix.mul_one,p.dst]

theorem Iso.square (p : Iso U) (A : Matrix I I ℂ) :
    carry U A ^ 2 = carry U (A^2) := by
  rw [pow_two,pow_two]
  calc
    _ = carry U A * (U*A*Uᴴ) := rfl
    _ = _ := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,p.intertwines,Matrix.mul_assoc U A A,carry]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem carry_add (U : Matrix J I ℂ) (A B : Matrix I I ℂ) :
    carry U (A+B) = carry U A + carry U B := by
  rw [carry,Matrix.mul_add,Matrix.add_mul,carry,carry]

omit [Fintype J] [DecidableEq I] [DecidableEq J] in
theorem carry_herm (U : Matrix J I ℂ) (h : H.IsHermitian) :
    (carry U H).IsHermitian := by
  unfold carry Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    h.eq,Matrix.mul_assoc]

end WilsonCompare

#print axioms WilsonCompare.Iso.intertwines
#print axioms WilsonCompare.Iso.one
#print axioms WilsonCompare.Iso.square
#print axioms WilsonCompare.carry_add
#print axioms WilsonCompare.carry_herm
