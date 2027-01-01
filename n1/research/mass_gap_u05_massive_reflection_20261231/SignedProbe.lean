import MassBridge.Along

/-! The massive connected response acts linearly on continuous marks and kills constants. -/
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
open XuGap.ActualU2SpinReality XuGap.ActualU1AdmittedPolarityU01
variable {c : ℂ} {X Y : Obs n}
variable {A : Fin k → Fin k → Config n → Obs n} {F : Fin k → Config n → Obs n}
variable {c' : Fin k → ℂ}

theorem matrix_probe {L : Config n → ℝ} {Y : Fin k → Fin k → Config n → ℂ}
    {G : Config n → ℂ} (p : Continuous L) (v : Continuous G)
    (t : ∀ x y, Continuous (Y x y)) (e : ∀ s, moment β L G s ≠ 0) (c : Fin k → ℂ) :
    LinearProbe (fun M => (quadratic c
      (fun x y => connected β L (Y x y) G M)).re) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro ι s f g
    have q (x y : Fin k) := connected_sum p (t x y) v e s g
    simp only [q]
    exact quadratic_sum c s (fun i x y => connected β L (Y x y) G (f i))
  · intro r M
    simp only [connected_scale]
    exact quadratic_real_scale c _ r
  · intro r
    simp [connected_const _ _ _ _ e,quadratic]
  · intro M m' r
    have q (x y : Fin k) := connected_shift p (t x y) v e m' r
    simp only [q]

theorem signed_probe (he : Even n) (hm : 0 ≤ m) (h1 : m ≤ 1)
    (h : ∀ x y, A x y ∈ Good n) (a : Fin 4)
    (β u : ℝ) (d : ℕ) (c : Fin k → ℂ) : LinearProbe (signedMass a β u m d A c) := by
  exact matrix_probe (Y:=fun x y => weightedSoft β u m d (A x y))
    (G:=weightedSoft β u m d (1 : Config n → Obs n)) (surface_cont a u d)
    (continuous_soft (good_const 1) β u m d)
    (fun x y => continuous_soft (h x y) β u m d) (cost_ne he hm h1 a β u d) c

#print axioms MassBridge.matrix_probe
#print axioms MassBridge.signed_probe

end MassBridge
end
