import BoundaryWords.Pressure

/-! One soft count below one half at one polynomial mass scale suffices. The converse will force arbitrarily small counts. -/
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

def SoftTest (tr : Trajectory) (i : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∀ᶠ N in atTop, softCount tr i N (tr.a N^k) ≤ 1/2

theorem soft_stable (p : 0 < m) (b : m ≤ 1) (e : softCount tr i N m ≤ 1/2) :
    partitionSize tr i N m ≤ 2 * partitionSize tr i N 0 := by
  have q : 0 < partitionSize tr i N m := (sharp_pos tr i N).trans_le
    (vacuum_comparison (tr.lattice i N).even p b _)
  have g := (integrated_pressure (tr.lattice i N).even p b (tr.β i N)).1
  have r := (div_le_iff₀ q).mp e
  unfold partitionSize at *
  linarith

theorem SoftTest.reference (h : SoftTest tr i) : ∃ M, Reference tr i M := by
  obtain ⟨k,_,g⟩ := h
  refine ⟨fun N => tr.a N ^ k,?_,?_,?_⟩
  · filter_upwards [fine tr] with N a
    exact ⟨pow_pos (tr.a_pos _) _,pow_le_one₀ (tr.a_pos _).le a⟩
  · simpa only [scale,inv_pow] using (growth_scale tr).pow k
  · apply (growth_const tr 2).mono
    filter_upwards [fine tr,g] with N a e
    exact ⟨by positivity,(div_le_iff₀ (sharp_pos tr i N)).mpr
      (soft_stable (pow_pos (tr.a_pos _) _) (pow_le_one₀ (tr.a_pos _).le a) e)⟩

#print axioms BoundaryWords.SoftTest
#print axioms BoundaryWords.soft_stable
#print axioms BoundaryWords.SoftTest.reference

end BoundaryWords
end
