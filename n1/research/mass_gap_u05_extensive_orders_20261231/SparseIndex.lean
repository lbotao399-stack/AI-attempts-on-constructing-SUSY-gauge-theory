import LinkVolume.Vanishing
import SeaDisk.PowersOfTwo

/-! On vanishing-density paths the dyadic order is eventually uncapped and the index lies in the original test list. -/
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
variable {f : ℕ → ℕ}

theorem full_count (tr : Trajectory) (i N : ℕ) :
    sites tr i N ≤ pairCount (tr.size i N) := by rw [pair_sites]; omega

theorem raw_small (p : Vanishing tr i (fun N => 2^(f N+1))) :
    ∀ᶠ N in atTop, 2^(f N+1) < pairCount (tr.size i N) := by
  filter_upwards [thin_iff.mpr p 1] with N e
  rw [one_mul] at e
  exact lt_of_lt_of_le e (full_count tr i N)

theorem raw_index (p : Vanishing tr i (fun N => 2^(f N+1))) :
    ∀ᶠ N in atTop, f N ≤ (pairCount (tr.size i N)).log2 ∧
      testOrder (tr.size i N) (f N) = 2^(f N+1) := by
  filter_upwards [raw_small p] with N e
  refine ⟨(Nat.le_log2 ((sites_pos tr i N).trans_le (full_count tr i N)).ne').mpr ?_,min_eq_right e.le⟩
  exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ _)) e.le

theorem drop_cap (a : Thin (fun N => testOrder (tr.size i N) (f N)) (sites tr i)) :
    Vanishing tr i (fun N => 2^(f N+1)) := by
  apply thin_iff.mp
  intro m
  filter_upwards [a m,a 1] with N b h
  rw [one_mul] at h
  have e : testOrder (tr.size i N) (f N) = 2^(f N+1) := by
    have q := full_count tr i N
    unfold testOrder at h ⊢
    omega
  rwa [e] at b

#print axioms LinkVolume.full_count
#print axioms LinkVolume.raw_small
#print axioms LinkVolume.raw_index
#print axioms LinkVolume.drop_cap

end LinkVolume
end
