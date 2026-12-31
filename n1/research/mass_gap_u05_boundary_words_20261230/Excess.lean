import BoundaryWords.PowerChoice

/-! Existence of a polynomial reference implies an arbitrarily accurate relative vacuum approximation by sufficiently high fixed powers. -/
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

def partitionSize (tr : Trajectory) (i N : ℕ) (m : ℝ) :=
  ‖denominator (n:=tr.size i N) (tr.β i N) m‖

theorem sharp_pos (tr : Trajectory) (i N : ℕ) : 0 < partitionSize tr i N 0 :=
  norm_pos_iff.mpr (denominatorA_nz tr i N)

theorem fine (tr : Trajectory) : ∀ᶠ N in atTop, tr.a N ≤ 1 :=
  (tr.a_lim.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h => le_of_lt h

theorem Reference.excess (q : Reference tr i M) (l : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ N in atTop, 4*tr.a N^k ≤ 1 ∧
      partitionSize tr i N (4*tr.a N^k) - partitionSize tr i N 0 ≤
        tr.a N^l * partitionSize tr i N 0 := by
  obtain ⟨b,hb⟩ := q.inverse
  obtain ⟨c,hc⟩ := q.partition
  filter_upwards [eventually_ge_atTop ((l+c)*2 + (b+1))] with k e
  filter_upwards [q.mass,hb,hc,scale_ge tr 4,fine tr] with N p g f a w
  have h := tr.a_pos N
  have r := choose_lighter a p.1 ((le_abs_self _).trans g) e
  have s := pow_le_one₀ (n:=l+c) h.le w
  have v := lighter (tr.lattice i N).even p.1 p.2 (by positivity) s (by positivity) r (tr.β i N)
  have j : partitionSize tr i N (M N) ≤ scale tr N ^ c * partitionSize tr i N 0 :=
    (div_le_iff₀ (sharp_pos tr i N)).mp ((le_abs_self _).trans f)
  refine ⟨r.trans (mul_le_one₀ (pow_le_one₀ (by positivity) s) p.1.le p.2),?_⟩
  exact v.trans ((mul_le_mul_of_nonneg_left j (by positivity)).trans_eq
    (by rw [← mul_assoc,power_cancel]))

#print axioms BoundaryWords.partitionSize
#print axioms BoundaryWords.sharp_pos
#print axioms BoundaryWords.fine
#print axioms BoundaryWords.Reference.excess

end BoundaryWords
end
