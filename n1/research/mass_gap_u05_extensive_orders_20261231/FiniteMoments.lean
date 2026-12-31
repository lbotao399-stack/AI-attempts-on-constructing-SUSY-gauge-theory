import LinkVolume.CutAccuracy
import LinkVolume.PowerMargin

/-! Approximate the entire table of unscaled moments in a single finite sign computation. The denominator is common to all orders. -/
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

def depthAll (tr : Trajectory) (i N l : ℕ) := terms tr i N (l+budget tr i N)

def finiteMoment (n : ℕ) [NeZero n] (β : ℝ) (d j : ℕ) :=
  readPerturbed β (finiteOverlap d) (fun _ => bilinear n ^ j)

theorem depthAll_eq (tr : Trajectory) (i N l : ℕ) :
    depthAll tr i N l =
      ⌈1024*(Real.log 256 + ((98*sites tr i N + (l+2):ℕ):ℝ)*Real.log (scale tr N))⌉₊ := by
  rw [depthAll,terms,depth,margin,budget,
    show 38*sites tr i N + (l+60*sites tr i N+2) = 98*sites tr i N + (l+2) by omega,
    Real.log_div (by norm_num) (pow_ne_zero _ (tr.a_pos N).ne'),Real.log_pow,scale,Real.log_inv]
  simp [sub_eq_add_neg]

theorem finite_moments (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ l d, depthAll tr i N l ≤ d →
      SeaDisk.partition (n:=tr.size i N) (tr.β i N) (finiteOverlap d) ≠ 0 ∧
      ∀ j ≤ pairCount (tr.size i N),
      ‖finiteMoment (tr.size i N) (tr.β i N) d j - amplitude (tr.size i N) (tr.β i N) j‖
        ≤ tr.a N^l := by
  filter_upwards [power_weight tr i,sufficient tr i] with N p h
  intro l d e
  obtain ⟨a,b⟩ := h _ _ e
  refine ⟨a,fun j u => ?_⟩
  exact (b _ (good_const _) _ (pow_nonneg (scale_pos tr N).le _) (fun _ => p j u)).trans_eq
    (absorb _ _ _ _)

#print axioms LinkVolume.depthAll
#print axioms LinkVolume.finiteMoment
#print axioms LinkVolume.depthAll_eq
#print axioms LinkVolume.finite_moments

end LinkVolume
end
