import MassBridge.HalfStep

/-! Superpolynomial control of the entire strict matrix under the half-spacing move at the actual mass. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}
open GoT
variable {w p q : Word} {A B L : SeriesWord} {j' : ℕ}

def full (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) :=
  fun x y => massWord D i N (doubled D μ (W x) (W y))

theorem positioned (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word) (x y : Fin k) :
    placed D i N μ W x y =
      massWord D i N (shiftList (PairedWords.delta tr μ N) (doubled D μ (W x) (W y))) := by
  rw [placed,sharpForm,packets,packet_inserted,read_insert]

theorem plane_matrix (f : Floor tr i) (p : NumberData D z) (s : ScalarPowers tr z i)
    (v : Conventions D) (hd : 0 < δ) (hw : ∀ j, Strict tr i μ δ D.G (W j)) (l : ℕ) :
    ∀ᶠ N in atTop, ∀ x y, ‖full D i N μ W x y - placed D i N μ W x y‖ ≤ tr.a N^l := by
  obtain ⟨K,h⟩ := active_powers f.window p s
  have g := floating_bound f h μ
  simp only [eventually_all,full,positioned]
  intro x y
  exact mass_move v p g hd (doubled_inside (D:=D) (hw x) (hw y)) l

#print axioms MassBridge.full
#print axioms MassBridge.positioned
#print axioms MassBridge.plane_matrix

end MassBridge
end
