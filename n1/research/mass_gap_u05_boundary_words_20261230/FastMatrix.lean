import BoundaryWords.Suppression
import BoundaryWords.SeaTest

/-! A fixed positive sea and scalar growth imply uniform half-step control on every strict finite reflection family. -/
noncomputable section
namespace BoundaryWords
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
open ThermalWords
open XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualU1WilsonFrameU01
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
variable {a : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {tr : Trajectory} {i N : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
variable {r m η : ℝ}

variable {M : ℕ → ℝ} {K : Label → ℕ} {b l : ℕ}

theorem fast_matrix (v : Conventions D) (p : NumberData D z)
    (q : Reference tr i M) (s : ScalarPowers tr z i)
    (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j)) (l : ℕ) :
    ∀ᶠ N in atTop, ∀ x y,
      ‖actualMatrix D i N μ W x y - shiftMatrix D i N μ W x y‖ ≤ tr.a N ^ l := by
  obtain ⟨K,t⟩ := powers_of q p s
  obtain ⟨b,g⟩ := reading_size q t μ
  simp only [eventually_all]
  intro x y
  exact fast_move v p g hd (doubled_inside (D:=D) (hw x) (hw y)) l

theorem fast_unshift (v : Conventions D) (p : NumberData D z)
    (q : Reference tr i M) (s : ScalarPowers tr z i)
    (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j)) (hr : 0 < r) :
    ∀ᶠ N in atTop, ∀ x y,
      ‖actualMatrix D i N μ W x y - shiftMatrix D i N μ W x y‖ ≤ r := by
  filter_upwards [fast_matrix v p q s hd hw 1,tr.a_lim.eventually (gt_mem_nhds hr)]
    with N h a x y
  exact (h x y).trans (by simpa only [pow_one] using a.le)

#print axioms BoundaryWords.fast_matrix
#print axioms BoundaryWords.fast_unshift

end BoundaryWords
end
