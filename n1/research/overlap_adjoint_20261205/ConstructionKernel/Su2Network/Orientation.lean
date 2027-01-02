import Su2Network.Binomial

/-! The simultaneous exponential chart uses all three adjoint generators at each positive link. Reverse transport is the transpose on the entire complex chart. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Network
open XuGap.Su2Construction.Scalar
open XuGap.Su2Construction.Fine
open XuGap.Su2Construction.Weighted
open XuGap.Su2Construction.Block
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01
open ActualU1WilsonFrameU01 ActualU1AdmittedPolarityU01
open ActualU1BlockShiftU01 ActualU1PolaritySpectralU01
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

/-- The three independent color directions on each oriented link. -/
def generator (i : Fin 3) : ColorM :=
  Matrix.stdBasisMatrix (i+1) (i+2) (1:ℂ) - Matrix.stdBasisMatrix (i+2) (i+1) (1:ℂ)

theorem generator_skew (i : Fin 3) : (generator i)ᵀ = -generator i := by
  simp [generator,Matrix.transpose_sub,Matrix.transpose_stdBasisMatrix]

theorem generator_product (i : Fin 3) :
    (generator i)ᴴ * generator i * ((generator i)ᴴ * generator i) =
       (generator i)ᴴ * generator i := by
  have h : i+1 ≠ i+2 := by fin_cases i <;> decide
  simp [generator,sub_mul,mul_sub,h,Ne.symm h,add_mul,mul_add]

theorem generator_norm (i : Fin 3) : ‖generator i‖ ≤ 1 := by
  let P := (generator i)ᴴ * generator i
  have hh := Matrix.l2_opNorm_conjTranspose_mul_self P
  rw [show Pᴴ = P by simp [P],show P * P = P from generator_product i] at hh
  have h : ‖P‖ ≤ 1 := by nlinarith
  rw [show ‖P‖ = _ from Matrix.l2_opNorm_conjTranspose_mul_self (generator i)] at h
  nlinarith

theorem span_skew (A : ColorM) (h : Aᵀ = -A) :
    ∑ i : Fin 3, A (i+1) (i+2) • generator i = A := by
  have hs (i j : Fin 3) : A j i = - A i j := congrArg (fun B => B i j) h
  have hd (i : Fin 3) : A i i = 0 := by
    have he := hs i i
    linear_combination (norm := ring) he / 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (config := { decide := true }) [generator,Fin.sum_univ_succ,Matrix.stdBasisMatrix,hd,
      show (1:Fin 3)+2=0 by decide,show (2:Fin 3)+1=0 by decide,
      show (2:Fin 3)+2=1 by decide,show (1:Fin 3)+1=2 by decide] <;>
    exact (hs _ _).symm

def rotations (u : Chart n) (e : Link n) : ColorM := ∑ i : Fin 3, u (e,i) • generator i

def move (U : Config n) (u : Chart n) : Links n :=
  fun e => actual U e * NormedSpace.exp ℂ (rotations u e)

theorem move_zero (U : Config n) : move U 0 = actual U := by
  ext1 e
  simp [move,rotations,NormedSpace.exp_zero]

theorem move_reverse (U : Config n) (u : Chart n) (e : Link n) :
    (move U u e)ᵀ * move U u e = 1 := by
  have hs : (rotations u e)ᵀ = -rotations u e := by
    simp [rotations,Matrix.transpose_sum,Matrix.transpose_smul,generator_skew,Finset.sum_neg_distrib]
  rw [move,Matrix.transpose_mul,← Matrix.exp_transpose,hs,mul_assoc,
    ← mul_assoc (actual U e)ᵀ,actual_reverse,one_mul,← Matrix.exp_add_of_commute ℂ _ _
      ((Commute.refl _).neg_left),neg_add_cancel,NormedSpace.exp_zero]

end XuGap.Su2Construction.Network
end
