import BoundaryWords.PlusTest

/-! The two positive masses, the softened mode count, and the one-site bound are equivalent at each fixed physical period. -/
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
open LatticeGap.Xi

theorem Reference.bare (q : Reference tr i M) : BareTest tr i := by
  obtain ⟨k,h,t⟩ := ((q.decay 2).and (eventually_ge_atTop 2)).exists
  let b := k-2
  have v : b+2 = k := by omega
  refine ⟨b,?_⟩
  have z := side_strict tr i
  filter_upwards [h,fine tr,tr.a_lim.eventually
    (gt_mem_nhds (by positivity : 0 < 4*tr.side i^4))] with N d f g
  have a := tr.a_pos N
  have p : 0 < tr.a N^(b+2) := by positivity
  have s : tr.a N^(b+2) ≤ 1 := pow_le_one₀ a.le f
  apply (scaled_plus a s).mpr
  refine (mul_le_of_le_one_left (count_nonneg _ _ _ p s)
    (sub_le_self _ p.le)).trans ?_
  rw [v]
  exact d.trans (by rw [pow_two]; exact mul_le_mul_of_nonneg_right (le_of_lt g) a.le)

theorem bare_iff (tr : Trajectory) (i : ℕ) : BareTest tr i ↔ ∃ M, Reference tr i M :=
  ⟨fun h => h.soft.reference,fun ⟨_,q⟩ => q.bare⟩

theorem positive_tests (tr : Trajectory) (i : ℕ) :
    (BareTest tr i ↔ SoftTest tr i) ∧ (SoftTest tr i ↔ Stable tr i) :=
  ⟨(bare_iff _ _).trans (Iff.trans (stable_iff _ _).symm (soft_iff _ _).symm),soft_iff _ _⟩

#print axioms BoundaryWords.Reference.bare
#print axioms BoundaryWords.bare_iff
#print axioms BoundaryWords.positive_tests

end BoundaryWords
end
