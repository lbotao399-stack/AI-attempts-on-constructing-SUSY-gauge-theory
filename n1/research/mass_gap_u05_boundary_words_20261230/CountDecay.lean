import BoundaryWords.SoftCriterion

/-! With polynomial control one can force arbitrarily fast decay of the expected soft count by taking a sufficiently high fixed power of the spacing. -/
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

theorem Reference.decay (q : Reference tr i M) (l : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, softCount tr i N (tr.a N^k) ≤ tr.a N^l := by
  obtain ⟨b,t⟩ := slots_grow tr i
  filter_upwards [q.excess (l+b)] with k u
  filter_upwards [t,u,fine tr] with N a e y
  let m := tr.a N^k
  have p : 0 < m := pow_pos (tr.a_pos N) _
  have h : m ≤ 1 := pow_le_one₀ (tr.a_pos N).le y
  have v : partitionSize tr i N 0 ≤ partitionSize tr i N m :=
    vacuum_comparison (tr.lattice i N).even p h _
  have r : partitionSize tr i N m ≤ partitionSize tr i N (4*m) :=
    partition_increasing (tr.lattice i N).even p (by linarith) e.1 _
  have g := (sub_le_sub r (le_refl (partitionSize tr i N 0))).trans e.2
  have d := integrated_pressure (tr.lattice i N).even p h (tr.β i N)
  apply (div_le_iff₀ ((sharp_pos tr i N).trans_le v)).mpr
  refine d.2.trans ((mul_le_mul ((le_abs_self _).trans a) g (sub_nonneg.mpr v)
    (pow_nonneg (scale_pos tr N).le _)).trans ?_)
  rw [← mul_assoc,mul_comm (scale tr N ^ b),power_cancel]
  exact mul_le_mul_of_nonneg_left v (pow_nonneg (tr.a_pos N).le _)

theorem Reference.soft (q : Reference tr i M) : SoftTest tr i := by
  obtain ⟨k,t,e⟩ := ((q.decay 1).and (eventually_gt_atTop 0)).exists
  refine ⟨k,e,?_⟩
  filter_upwards [t,tr.a_lim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with N g a
  rw [pow_one] at g
  exact g.trans (le_of_lt a)

theorem soft_iff (tr : Trajectory) (i : ℕ) : SoftTest tr i ↔ Stable tr i :=
  ⟨fun h => (stable_iff _ _).mpr h.reference,fun h => h.reference.choose_spec.soft⟩

#print axioms BoundaryWords.Reference.decay
#print axioms BoundaryWords.Reference.soft
#print axioms BoundaryWords.soft_iff

end BoundaryWords
end
