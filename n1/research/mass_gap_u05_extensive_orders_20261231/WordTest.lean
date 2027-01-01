import LinkVolume.Vanishing
import SeaDisk.AllOrders

/-! The exponent can depend on the complete sequence of words, whose length may diverge. No common exponent or cutoff is assumed. -/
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

def WordTest (tr : Trajectory) (i : ℕ) : Prop :=
  ∀ w : ∀ N, List (Slot (tr.size i N)), Vanishing tr i (fun N => (w N).length) →
    ∃ b : ℕ, ∀ᶠ N in atTop,
      total (tr.β i N) (w N) / ‖denominatorA tr i N‖ ≤ (scale tr N^b)^(w N).length

theorem word_iff (tr : Trajectory) (i : ℕ) : AllAbsolute tr i ↔ WordTest tr i := by
  let X := fun N => List (Slot (tr.size i N))
  let Q := fun (N : ℕ) (w : X N) (b : ℕ) =>
    total (tr.β i N) w / ‖denominatorA tr i N‖ ≤ (scale tr N^b)^w.length
  let size := fun (N : ℕ) (w : X N) => w.length
  let start : ∀ N, X N := fun _ => []
  have r : Thin (fun N => size N (start N)) (sites tr i) := by
    intro m
    exact Eventually.of_forall fun N => by simpa [start,size] using sites_pos tr i N
  have h : ∀ᶠ N in atTop, ∀ w, Monotone (Q N w) := by
    filter_upwards [scale_ge tr 1] with N a
    intro w b c le e
    exact e.trans (pow_le_pow_left₀ (pow_nonneg (scale_pos tr N).le _)
      (pow_le_pow_right₀ a le) _)
  have g := path_test start r h (fun m => ⟨19*m,extensive_words tr i m⟩)
  simp only [thin_iff] at g
  exact g

#print axioms LinkVolume.WordTest
#print axioms LinkVolume.word_iff

end LinkVolume
end
