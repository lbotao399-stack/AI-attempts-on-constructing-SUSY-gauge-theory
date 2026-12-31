import LinkVolume.TinyLoss
import SeaDisk.Physical

/-! Explicit closed disks around the original overlap. The exponent grows with volume and the perturbation may depend on all the links. -/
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
open XuGap.OriginalMeasure
variable {z : ℂ} {S : Config n → Op n}

theorem tiny_uniform (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l, ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (tiny tr i N l) → Probeable (tr.β i N) S →
      ‖SeaDisk.partition (tr.β i N) S - denominatorA tr i N‖ ≤
        tr.a N^l * ‖denominatorA tr i N‖ := by
  filter_upwards [tiny_loss tr i] with N e
  intro l S h p
  have t := partition_cost (tr.lattice i N).even zero_lt_one le_rfl h p
  rw [unit_sea (tr.lattice i N).even] at t
  have q := e l
  rw [expense,div_mul_eq_mul_div,div_le_iff₀ (norm_pos_iff.mpr (denominatorA_nz _ _ _))] at q
  exact t.trans q

theorem tiny_regular (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (tiny tr i N 1) → Probeable (tr.β i N) S →
      SeaDisk.partition (tr.β i N) S ≠ 0 := by
  filter_upwards [tiny_uniform tr i,tr.a_lim.eventually (gt_mem_nhds zero_lt_one)] with N h a
  intro S e j w
  have q := h 1 S e j
  rw [w,zero_sub,norm_neg,pow_one] at q
  exact not_le.mpr (mul_lt_of_lt_one_left (norm_pos_iff.mpr (denominatorA_nz tr i N))
    (show tr.a N < 1 from a)) q

theorem tiny_disk (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, Free (sea (tr.size i N) (tr.β i N)) (tiny tr i N 1) := by
  filter_upwards [tiny_regular tr i] with N h
  intro z a
  rw [← partition_mass]
  exact h _ (mass_near _ _ a) (probeable_mass _ _ _)

#print axioms LinkVolume.tiny_uniform
#print axioms LinkVolume.tiny_regular
#print axioms LinkVolume.tiny_disk

end LinkVolume
end
