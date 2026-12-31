import LinkVolume.TrajectoryCost
import SeaDisk.PairCost

/-! A single budget for every power of the bilinear up to the exact Majorana pair count. The scale exponent uses the dimension four. -/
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

theorem slot_bound (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, (Fintype.card (Slot (tr.size i N)):ℝ) ≤ scale tr N^5 := by
  filter_upwards [scale_ge tr (12*tr.side i^4)] with N h
  rw [ThermalWords.slots,pair_sites,sites]
  push_cast
  rw [size_factor]
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right h
    (show 0 ≤ scale tr N^4 by positivity)).trans_eq (by ring))

def budget (tr : Trajectory) (i N : ℕ) := 60 * sites tr i N

theorem power_weight (tr : Trajectory) (i : ℕ) :
    ∀ᶠ N in atTop, ∀ j ≤ pairCount (tr.size i N),
      weighted 1 (bilinear (tr.size i N) ^ j) ≤ scale tr N ^ budget tr i N := by
  filter_upwards [slot_bound tr i,scale_ge tr 1] with N h s
  intro j t
  have w := bilinear_powers (tr.size i N) 1 j
  rw [Real.sqrt_one,inv_one,mul_one,← pow_mul] at w
  apply w.trans
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h _).trans
  rw [← pow_mul]
  apply pow_le_pow_right₀ s
  rw [pair_sites] at t
  unfold budget
  omega

theorem absorb (tr : Trajectory) (N l d : ℕ) :
    tr.a N ^ (l+d) * scale tr N ^ d = tr.a N ^ l := by
  rw [pow_add,scale,inv_pow,mul_assoc,mul_inv_cancel₀
    (pow_ne_zero _ (tr.a_pos N).ne'),mul_one]

#print axioms LinkVolume.slot_bound
#print axioms LinkVolume.budget
#print axioms LinkVolume.power_weight
#print axioms LinkVolume.absorb

end LinkVolume
end
