import BoundaryWords.Excess

/-! A two-mass stability test. Both integrals use the same gauge law and strictly positive bare masses. The massless vacuum is absent from this hypothesis. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open XuGap.ActualU2GaugeMass XuGap.ActualU2VacuumSign XuGap.ActualU2PfaffianBinomial
open XuGap.ActualU2PfaffianCongruence XuGap.ActualU2AdmittedSkew
open XuGap.ActualU1SignScalarU01
open ThermalWords
variable {n : ℕ} [NeZero n] {U : Config n} {β m u s : ℝ} {k : ℕ}
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
open XuGap.ActualU1AdmittedPolarityU01
variable {A : Op n} {t r : ℝ}
open scoped ComplexOrder
open MeasureTheory LatticeGap TwistedVacuum PairedWords
open XuGap.ActualU1SourceWellDefinedU01
open LatticeDag.BoundsSplit
variable {tr : Trajectory} {i N b l c j : ℕ} {M : ℕ → ℝ}

def Stable (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ N in atTop,
    partitionSize tr i N (4*tr.a N^k) ≤ 3/2 * partitionSize tr i N (tr.a N^k)

theorem Reference.stable (q : Reference tr i M) : Stable tr i := by
  obtain ⟨k,t,e⟩ := ((q.excess 1).and (eventually_gt_atTop 0)).exists
  refine ⟨k,e,?_⟩
  filter_upwards [t,tr.a_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with N g a
  have h := tr.a_pos N
  have y : 0 < tr.a N^k := by positivity
  have p : tr.a N ≤ 1/2 := le_of_lt a
  have z : partitionSize tr i N 0 ≤ partitionSize tr i N (tr.a N^k) :=
    vacuum_comparison (tr.lattice i N).even y (by linarith [g.1]) _
  have u := g.2
  rw [pow_one] at u
  linarith only [u,z,mul_le_mul_of_nonneg_right p (sharp_pos tr i N).le]

theorem four_small (tr : Trajectory) (e : 0 < k) :
    ∀ᶠ N in atTop, 4*tr.a N^k ≤ 1 := by
  filter_upwards [fine tr,tr.a_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))]
    with N t y
  have b : tr.a N < 1/4 := y
  have g := pow_le_pow_of_le_one (tr.a_pos N).le t (show 1 ≤ k from e)
  rw [pow_one] at g
  linarith

#print axioms BoundaryWords.Stable
#print axioms BoundaryWords.Reference.stable
#print axioms BoundaryWords.four_small

end BoundaryWords
end
