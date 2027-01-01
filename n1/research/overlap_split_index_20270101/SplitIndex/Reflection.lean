import WilsonCompare.Comparison

/-! A complex path to any self-adjoint unitary using its negative projection. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate ComplexOrder
open XuGap.ActualU1WilsonGapAlgebraU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1MatrixSpectralU01
open XuGap.ActualFiniteSU2OverlapU01 (signCoeff)
open IndexTransport
open WilsonCompare XuGap.ActualU1BlockShiftU01
namespace SplitIndex

variable {I : Type} [Fintype I] [DecidableEq I]
variable {A B : Matrix I I ℂ}

def scalar (t : ℝ) := Complex.exp ((t : ℂ) * Complex.I)

def pulse (A : Matrix I I ℂ) (t : ℝ) :=
  1 + (scalar t - 1) • IndexTransport.minus A

theorem scalar_unit (t : ℝ) : star (scalar t)*scalar t = 1 := by
  rw [Complex.star_def,Complex.conj_mul',scalar,Complex.norm_exp_ofReal_mul_I]
  norm_num

omit [Fintype I] in
theorem pulse_zero (A : Matrix I I ℂ) : pulse A 0 = 1 := by simp [pulse,scalar]

omit [Fintype I] in
theorem pulse_pi (A : Matrix I I ℂ) : pulse A Real.pi = A := by
  rw [pulse,scalar,Complex.exp_pi_mul_I,IndexTransport.minus,smul_smul]
  module

omit [Fintype I] in
theorem pulse_continuous (A : Matrix I I ℂ) : Continuous (pulse A) := by
  unfold pulse scalar
  fun_prop

theorem pulse_commute (h : Commute A B) (t : ℝ) : Commute (pulse A t) B :=
  (Commute.one_left _).add_left ((((Commute.one_left _).sub_left h).smul_left _).smul_left _)

theorem pulse_unit (s : star A = A) (q : A*A = 1) (t : ℝ) :
    star (pulse A t)*pulse A t = 1 := by
  have p : star (IndexTransport.minus A) = IndexTransport.minus A := by
    simp [IndexTransport.minus,star_smul,star_sub,s]
  have z : star (scalar t) - 1 + (scalar t - 1) +
      (star (scalar t)-1)*(scalar t-1) = 0 := by
    linear_combination scalar_unit t
  rw [pulse,star_add,star_one,star_smul,p,star_sub,star_one,add_mul,one_mul,
    mul_add,mul_one,smul_mul_assoc,mul_smul_comm,IndexTransport.minus_sq q,smul_smul]
  conv_rhs => rw [← add_zero (1:Matrix I I ℂ), ← zero_smul ℂ (IndexTransport.minus A), ← z]
  module

end SplitIndex

#print axioms SplitIndex.scalar_unit
#print axioms SplitIndex.pulse_zero
#print axioms SplitIndex.pulse_pi
#print axioms SplitIndex.pulse_continuous
#print axioms SplitIndex.pulse_commute
#print axioms SplitIndex.pulse_unit
