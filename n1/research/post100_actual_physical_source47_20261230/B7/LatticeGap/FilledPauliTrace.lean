import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
/-! Actual SU2 adjoint orientation from literal i-Pauli triple trace,
not inferred only from orthogonality. -/
noncomputable section
open scoped BigOperators Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1GaugeAdmissionU01
open Complex
namespace LatticeGap.FilledAdjointOrientation

def eps (a b c : Fin 3) : ℂ :=
  if (a=0 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) then 1
  else if (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2) ∨ (a=2 ∧ b=1 ∧ c=0) then -1 else 0

def gI : GaussianInt := ⟨0,1⟩
def gBasis : Fin 3 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![!![0,gI;gI,0],!![0,1;-1,0],!![gI,0;0,-gI]]
def gEps (a b c : Fin 3) : GaussianInt :=
  if (a=0 ∧ b=1 ∧ c=2) ∨ (a=1 ∧ b=2 ∧ c=0) ∨ (a=2 ∧ b=0 ∧ c=1) then 1
  else if (a=0 ∧ b=2 ∧ c=1) ∨ (a=1 ∧ b=0 ∧ c=2) ∨ (a=2 ∧ b=1 ∧ c=0) then -1 else 0

set_option maxHeartbeats 50000 in
theorem gBasis_trace (a b c : Fin 3) :
    Matrix.trace (gBasis a*gBasis b*gBasis c) = 2*gEps a b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem gBasis_map (a : Fin 3) : (gBasis a).map GaussianInt.toComplex = colorBasis a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [gBasis,gI,colorBasis,GaussianInt.toComplex_def',Matrix.map_apply]

theorem gEps_map (a b c : Fin 3) : GaussianInt.toComplex (gEps a b c) = eps a b c := by
  unfold gEps eps
  split <;> simp_all
  split <;> simp_all

theorem matrix_trace_map (A : Matrix (Fin 2) (Fin 2) GaussianInt) :
    GaussianInt.toComplex (Matrix.trace A) = Matrix.trace (A.map GaussianInt.toComplex) := by
  simp [Matrix.trace,Matrix.map_apply]

theorem basis_trace_eps (a b c : Fin 3) :
    Matrix.trace (colorBasis a * colorBasis b * colorBasis c) = 2 * eps a b c := by
  have h := congrArg GaussianInt.toComplex (gBasis_trace a b c)
  rw [matrix_trace_map,Matrix.map_mul,Matrix.map_mul,gBasis_map,gBasis_map,gBasis_map,
    map_mul,map_ofNat,gEps_map] at h
  exact h

#print axioms gBasis_trace
#print axioms gBasis_map
#print axioms gEps_map
#print axioms basis_trace_eps
end LatticeGap.FilledAdjointOrientation
end
