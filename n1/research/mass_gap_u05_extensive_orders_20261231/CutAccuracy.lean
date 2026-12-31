import LinkVolume.IntegrableCut
import LinkVolume.Depth
import LinkVolume.NormalizedWord

/-! A prescribed finite binomial polynomial controls every normalized monomial, at every requested accuracy, after a single cutoff at a given period. -/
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

def terms (tr : Trajectory) (i N l : ℕ) := depth (margin tr i N l)

theorem sufficient (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l d, terms tr i N l ≤ d →
      SeaDisk.partition (n:=tr.size i N) (tr.β i N) (finiteOverlap d) ≠ 0 ∧
      ∀ P ∈ LatticeDag.Compact.Good (tr.size i N), ∀ B : ℝ, 0 ≤ B →
        (∀ U, weighted 1 (P U) ≤ B) →
        ‖readPerturbed (tr.β i N) (finiteOverlap d) P - expect (tr.β i N) 0 P‖ ≤
          tr.a N^l * B := by
  filter_upwards [margin_nz tr i,normalized tr i] with N z h
  intro l d e
  have a := deep_cut (n:=tr.size i N) (tr.β i N) (margin_pos tr i N l) e
  exact ⟨z _ _ a (cut_probeable _ _),fun P q B p v =>
    h _ _ a (cut_probeable _ _) P q B p v (cut_summable _ _ q)⟩

theorem all_lengths (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l d, terms tr i N l ≤ d →
      ∀ w : List (Slot (tr.size i N)),
      ‖readPerturbed (tr.β i N) (finiteOverlap d) (fun _ => mon w) -
        expect (tr.β i N) 0 (fun _ => mon w)‖ ≤ tr.a N^l := by
  filter_upwards [normalized_word tr i] with N h
  intro l d e w
  exact h _ _ (deep_cut _ (margin_pos tr i N l) e) (cut_probeable _ _) w
    (cut_summable _ _ (good_const _))

#print axioms LinkVolume.terms
#print axioms LinkVolume.sufficient
#print axioms LinkVolume.all_lengths

end LinkVolume
end
