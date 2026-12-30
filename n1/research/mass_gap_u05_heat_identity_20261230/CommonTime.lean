import ThermalWords.Relative
import ThermalWords.SharpDiagonal

/-! One heat time and one retuned coupling for all entries. No growing-cutoff bound on the original diagonal is a premise. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {B C : ℝ}
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords
variable {u m β : ℝ} {U : Config n}
variable {L : Config n → ℝ} {f g : Config n → ℂ} {β' t : ℝ}
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N k : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open scoped ComplexOrder

def PreparedTest (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (B δ β' u : ℝ) : Prop :=
  0 ≤ β' ∧ 0 ≤ u ∧ (∀ x, (meanGrid D i N μ W β' u x x).re ≤ B) ∧
  ∀ x y, enoughTime (tr.β i N) (δ * ‖denominatorA tr i N‖)
      (packet D i N μ (W x) (W y)) ≤ u ∧
    ‖insertion (tr.β i N) β' u (packet D i N μ (W x) (W y))‖ ≤ δ

theorem PreparedTest.bound (h : PreparedTest D i N μ W B δ β' u)
    (he : Even (tr.size i N)) (hp : (meanGrid D i N μ W β' u).PosSemidef)
    (hd : 0 < δ) (h1 : δ ≤ 1) (x y : Fin k) :
    ‖rawMatrix D i N μ W x y - denominatorA tr i N * meanGrid D i N μ W β' u x y‖ ≤
      (δ*(B+3))*‖denominatorA tr i N‖ := by
  rw [original_entry]
  obtain ⟨hu,hi⟩ := h.2.2.2 x y
  have b := sharp_diagonal ((gram_iff _).mpr hp) h.2.2.1 x y
  exact raw_error he (packet_good D i N μ (W x) (W y)) hd h1 (denominatorA_nz tr i N) hu b hi

#print axioms ThermalWords.PreparedTest
#print axioms ThermalWords.PreparedTest.bound

end ThermalWords
end
