import BoundaryWords.PositiveRatio

/-! The positive two-mass test is equivalent to the polynomial reference condition, with a constant factor two in the converse direction. -/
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

theorem stable_bound (e : 0 < k) (h : ∀ᶠ N in atTop,
    partitionSize tr i N (4*tr.a N^k) ≤ 3/2 * partitionSize tr i N (tr.a N^k)) :
    ∀ᶠ N in atTop, partitionSize tr i N (tr.a N^k) ≤ 2*partitionSize tr i N 0 := by
  filter_upwards [h,four_small tr e] with N a g
  have p := tr.a_pos N
  have b : 2*partitionSize tr i N (tr.a N^k) ≤
      partitionSize tr i N 0 + partitionSize tr i N (4*tr.a N^k) :=
    two_seas (tr.lattice i N).even (by positivity) g (tr.β i N)
  linarith only [a,b]

theorem Stable.reference (h : Stable tr i) : ∃ M,Reference tr i M := by
  obtain ⟨k,e,t⟩ := h
  refine ⟨fun N => tr.a N ^ k,?_,?_,?_⟩
  · filter_upwards [fine tr] with N a
    exact ⟨pow_pos (tr.a_pos _) _,pow_le_one₀ (tr.a_pos _).le a⟩
  · simpa only [scale,inv_pow] using (growth_scale tr).pow k
  · apply (growth_const tr 2).mono
    filter_upwards [stable_bound e t] with N a
    exact ⟨by positivity,(div_le_iff₀ (sharp_pos tr i N)).mpr a⟩

theorem stable_iff (tr : Trajectory) (i : ℕ) :
    Stable tr i ↔ ∃ M,Reference tr i M :=
  ⟨Stable.reference,fun ⟨_,h⟩ => h.stable⟩

#print axioms BoundaryWords.stable_bound
#print axioms BoundaryWords.Stable.reference
#print axioms BoundaryWords.stable_iff

end BoundaryWords
end
