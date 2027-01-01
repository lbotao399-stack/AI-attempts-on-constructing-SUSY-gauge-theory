import IndexTransport.Ranks
import IndexTransport.Diagonal

/-! The convention is negative rank minus half the full complex dimension. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {H : Matrix I I ℂ}

def rankBelow (A : Matrix I I ℂ) : ℕ :=
  Module.finrank ℂ (LinearMap.range (minus (matrixSign A)).mulVecLin)

theorem Covered.rank (h : Covered H) :
    signIndex H = (rankBelow H : ℂ) - (Fintype.card I : ℂ)/2 := by
  have e := trace_projection _ (minus_sq h.involution)
  change (minus (matrixSign H)).trace = (rankBelow H : ℂ) at e
  rw [← e,minus,Matrix.trace_smul,Matrix.trace_sub,Matrix.trace_one,smul_eq_mul,signIndex]
  ring

theorem Covered.integral (h : Covered H) (d : Even (Fintype.card I)) :
    ∃ k : ℤ, signIndex H = (k:ℂ) := by
  obtain ⟨m,e⟩ := d
  refine ⟨(rankBelow H:ℤ) - m,?_⟩
  rw [h.rank,e]
  push_cast
  ring

theorem Covered.twice (h : Covered H) :
    ∃ k : ℤ, (matrixSign H).trace = (k:ℂ) ∧ Even (k + Fintype.card I) := by
  refine ⟨(Fintype.card I:ℤ) - 2 * rankBelow H,?_,?_⟩
  · have e := h.rank
    unfold signIndex at e
    push_cast
    linear_combination -2 * e
  · exact ⟨(Fintype.card I:ℤ) - rankBelow H,by ring⟩

end IndexTransport

#print axioms IndexTransport.Covered.rank
#print axioms IndexTransport.Covered.integral
#print axioms IndexTransport.Covered.twice
