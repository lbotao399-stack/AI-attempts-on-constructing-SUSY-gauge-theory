import LinkVolume.Normalized

/-! Every ordered monomial, with arbitrary length and repetitions, has unit coefficient cost in the unit-mass norm. -/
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
open LatticeDag.Compact LatticeDag.Exchange
variable {P : Config n → Obs n} {B₀ : ℝ}

theorem normalized_word (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l, ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (margin tr i N l) → Probeable (tr.β i N) S →
      ∀ w : List (Slot (tr.size i N)),
      SummableLinks (tr.β i N) (SeaDisk.inserted S (fun _ => mon w)) →
      ‖readPerturbed (tr.β i N) S (fun _ => mon w) -
        expect (tr.β i N) 0 (fun _ => mon w)‖ ≤ tr.a N^l := by
  filter_upwards [normalized tr i] with N h
  intro l S e p w j
  have u := h l S e p _ (good_const (mon w)) 1 zero_le_one
    (fun _ => by simp [weighted_mon]) j
  rwa [mul_one] at u

theorem margin_nz (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l, ∀ S : Config (tr.size i N) → Op (tr.size i N),
      Near (tr.β i N) S (margin tr i N l) → Probeable (tr.β i N) S →
      SeaDisk.partition (tr.β i N) S ≠ 0 := by
  filter_upwards [margin_floor tr i] with N h
  intro l S e p
  exact norm_pos_iff.mp ((half_pos (norm_pos_iff.mpr (denominatorA_nz tr i N))).trans_le
    (floor_of_small (h _ _ e p)))

#print axioms LinkVolume.normalized_word
#print axioms LinkVolume.margin_nz

end LinkVolume
end
