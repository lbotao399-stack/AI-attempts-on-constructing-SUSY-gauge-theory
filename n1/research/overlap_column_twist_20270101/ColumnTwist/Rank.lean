import ColumnTwist.Length
import LatticeLinks.Support
import TwistedVacuum.Ket

/-! Particle number for the actual overlap projection at every point of nonzero gauge density. The difference uses the sign convention of the original index. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix Matrix.L2OpNorm
open TwistedVacuum
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
namespace ColumnTwist

variable {n : ℕ}

def half (S : Op n) : Op n := (1/2:ℂ) • (1 + S)

theorem reference_count :
    (half (chir (n:=n))).trace = (number (occupation (n:=n)) : ℂ) := by
  unfold Matrix.trace number
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  rintro ⟨x,i,c⟩ _
  fin_cases i <;>
    norm_num [half,occupation,Matrix.diag_apply,chir,liftSpin,gradingSpin]

theorem half_sq (S : Op n) (e : S*S = 1) : half S * half S = half S := by
  rw [half,smul_mul_smul_comm,add_mul,one_mul,mul_add,mul_one,e]
  module

variable (r : ActualU1FiniteRegulator) (U : r.gaugeConfig)

def occupied := half (polarity (wilsonH U))

def rank := Module.finrank ℂ (LinearMap.range (occupied r U).mulVecLin)

theorem rank_index (h : gaugeDensity r.beta U ≠ 0) :
    (number (occupation (n:=r.geometry.n)):ℤ) - (rank r U:ℤ) = indexValue r U := by
  have t : half (chir (n:=r.geometry.n)) - occupied r U = axialQ U := by
    rw [axialQ_formula,occupied,half,half]
    module
  have a := congrArg Matrix.trace t
  rw [Matrix.trace_sub,reference_count,axial_index r U h,occupied,
    trace_projection _ (half_sq _ (polarity_sq r.beta U h))] at a
  unfold rank occupied
  exact_mod_cast a

theorem on_support (h : gaugeDensity r.beta U ≠ 0) :
    (4:ℤ) ∣ (number (occupation (n:=r.geometry.n)):ℤ) - (rank r U:ℤ) := by
  rw [rank_index r U h]
  exact LatticeLinks.four r U h

end ColumnTwist

#print axioms ColumnTwist.reference_count
#print axioms ColumnTwist.half_sq
#print axioms ColumnTwist.rank_index
#print axioms ColumnTwist.on_support
