import LinkVolume.Running
import SeaDisk.Absolute

/-! At any fixed physical period the dimensionless cost is bounded by nineteen powers of the inverse spacing per site, even after a factor two per pair. -/
noncomputable section
namespace LinkVolume
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open scoped Matrix Matrix.L2OpNorm ComplexOrder BigOperators
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU2GaugeMass XuGap.ActualU2APShiftPower
open XuGap.ActualU2FlatKinetic XuGap.ActualU2FlatInvertibility
open XuGap.ActualU2GWAlgebra XuGap.ActualU2PfaffianBinomial
variable {n : ℕ} [NeZero n] {U V : Config n} {A B T : Op n}
variable {k : ℕ} {μ : Fin 4} {β δ r t : ℝ}
open SeaDisk
open XuGap.ActualU1SignScalarU01
open scoped Classical
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1AdjointChordU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1MatrixSpectralU01
open MeasureTheory XuGap.ActualU1GaugeContinuityU01
variable {c ε : ℝ} {u v : SU2} {P Q : Mat2}
open BoundaryWords ThermalWords TwistedVacuum PairedWords
open LatticeGap XuGap.ActualU1SourceWellDefinedU01
variable {ρ : ℝ} {g : Geometry}
open LatticeDag.BoundsSplit LatticeDag.Ordered
variable {tr : Trajectory} {i N j l m d b : ℕ}

def sites (tr : Trajectory) (i N : ℕ) := (tr.size i N)^4

def expense (tr : Trajectory) (i N : ℕ) :=
  gaugeMass (tr.size i N) (tr.β i N) / ‖denominatorA tr i N‖

theorem pair_sites (tr : Trajectory) (i N : ℕ) :
    pairCount (tr.size i N) = 6 * sites tr i N := by
  have t := double_count (tr.size i N)
  rw [slotCount_eq] at t
  unfold sites
  omega

theorem expense_nn (tr : Trajectory) (i N : ℕ) : 0 ≤ expense tr i N :=
  div_nonneg (mass_nonneg _ _) (norm_nonneg _)

theorem expense_bound (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, (2:ℝ)^pairCount (tr.size i N) * expense tr i N ≤
      (scale tr N^19)^sites tr i N := by
  obtain ⟨C,p,t⟩ := volume_cost
  filter_upwards [coupling_window tr i,scale_ge tr (2^6*C*tr.side i^18)] with N q d
  have w : expense tr i N ≤ (C*(tr.size i N:ℝ)^18)^sites tr i N :=
    (div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz tr i N))).mpr
      (t _ _ (tr.β_nonneg i N) q)
  apply (mul_le_mul_of_nonneg_left w (by positivity)).trans
  rw [pair_sites,pow_mul,← mul_pow,size_factor]
  apply pow_le_pow_left₀ (by positivity)
  have s := scale_pos tr N
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right d
    (show 0 ≤ scale tr N^18 by positivity)).trans_eq (by ring))

theorem expense_only (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, expense tr i N ≤ (scale tr N^19)^sites tr i N := by
  filter_upwards [expense_bound tr i] with N a
  exact (le_mul_of_one_le_left (expense_nn _ _ _) (one_le_pow₀ (by norm_num))).trans a

#print axioms LinkVolume.sites
#print axioms LinkVolume.expense
#print axioms LinkVolume.pair_sites
#print axioms LinkVolume.expense_nn
#print axioms LinkVolume.expense_bound
#print axioms LinkVolume.expense_only

end LinkVolume
end
