import TwistedVacuum.Vacuum

/-! The microscopic integrand is continuous everywhere, including off the admissible set. -/
noncomputable section
namespace TwistedVacuum
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm

open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]
open XuGap.ActualU1SourceWellDefinedU01

theorem walk_cont (S : Axes) (μ : Fin 4) : Continuous (fun U : Config n => walk S U μ) := by
  unfold walk
  by_cases h : μ ∈ S
  · simp only [if_pos h]
    exact magneticShift_continuous μ
  · simp only [if_neg h]
    exact shift_continuous μ

theorem mixed_cont (S : Axes) : Continuous (mixed S (n := n)) := by
  unfold mixed
  refine continuous_const.mul (continuous_const.add (continuous_finset_sum _ fun μ _ => ?_))
  have h := walk_cont (n := n) S μ
  exact (continuous_const.sub ((h.add h.matrix_conjTranspose).const_smul _)).add
    (continuous_const.mul ((h.sub h.matrix_conjTranspose).const_smul _))

omit [NeZero n] in
theorem continuous_functional {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (F : Fermions (Slot n) A) (u m : ℝ) :
    Continuous (fun H => functional F H u m) := by
  have hq : Continuous (quantize F) := by
    unfold quantize
    refine continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ => ?_
    exact (continuous_id.matrix_elem i j).smul continuous_const
  have he : Continuous (exponential (A := A)) := NormedSpace.exp_continuous
  exact Complex.continuous_re.comp (F.vacuum.continuous.comp
    ((continuous_const.mul (he.comp (hq.const_smul u))).mul continuous_const))

theorem weight_cont (u m : ℝ) (S : Axes) : Continuous (physicalWeight (n := n) u m S) :=
  (continuous_functional (bitFermions occupation) u m).comp (mixed_cont S)

#print axioms TwistedVacuum.walk_cont
#print axioms TwistedVacuum.mixed_cont
#print axioms TwistedVacuum.continuous_functional
#print axioms TwistedVacuum.weight_cont

end TwistedVacuum
end
