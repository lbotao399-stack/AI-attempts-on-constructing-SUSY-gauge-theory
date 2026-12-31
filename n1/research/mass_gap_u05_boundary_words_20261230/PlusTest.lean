import BoundaryWords.OneSite

/-! A bound one power better than the possible pole in the bare plus expectation suffices for the positive-sea condition. -/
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

theorem scaled_plus (h : 0 < tr.a N) (v : tr.a N^(b+2) ≤ 1) :
    barePlus tr i N (tr.a N^(b+2)) ≤ scale tr N ^ b ↔
    (1-tr.a N^(b+2))*softCount tr i N (tr.a N^(b+2)) ≤ 4*tr.side i^4*tr.a N := by
  have z := side_strict tr i
  have e := physical_condensate tr i N (show 0 < tr.a N^(b+2) by positivity) v
  rw [← mul_le_mul_iff_of_pos_left (show 0 < 4 * tr.side i^4 * tr.a N^(b+2) by positivity),
    ← e,mul_assoc (4 * tr.side i^4),Nat.add_comm b 2,power_cancel,
    show 4*tr.side i^4*tr.a N^2 = tr.a N*(4*tr.side i^4*tr.a N) by ring,
    mul_le_mul_iff_of_pos_left h]

theorem BareTest.soft (h : BareTest tr i) : SoftTest tr i := by
  obtain ⟨b,u⟩ := h
  have t := tr.a_lim.const_mul (4*tr.side i^4)
  rw [mul_zero] at t
  refine ⟨b+2,by omega,?_⟩
  filter_upwards [u,four_small tr (show 0 < b+2 by omega),
    t.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))] with N d g e
  have p : 0 < tr.a N^(b+2) := pow_pos (tr.a_pos _) _
  have y : 4*tr.side i^4*tr.a N < 1/4 := e
  have s := (scaled_plus (tr.a_pos N) (by linarith : tr.a N^(b+2) ≤ 1)).mp d
  exact (mul_le_mul_iff_of_pos_left (by linarith : 0 < 1-tr.a N^(b+2))).mp (by linarith)

#print axioms BoundaryWords.scaled_plus
#print axioms BoundaryWords.BareTest.soft

end BoundaryWords
end
