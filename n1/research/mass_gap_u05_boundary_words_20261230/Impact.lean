import BoundaryWords.Probe

/-! The exact connected response is real linear on continuous insertions, and constant shifts cancel. -/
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
variable {a μ : Fin 4} {x y : Site n} {d k : ℕ} {U V : Config n}
variable {u β s t : ℝ}
open scoped Classical ComplexOrder
variable {A : Fin k → Fin k → Config n → Obs n} {c : Fin k → ℂ}
variable {F : (Config n → ℝ) → ℝ} {L : Config n → ℝ} {ι : Type}

theorem impact_probe (hn : EvenBox n) (h : ∀ x y, A x y ∈ Good n) (a : Fin 4)
    (β u : ℝ) (d : ℕ) (c : Fin k → ℂ) : LinearProbe (impact a β u d A c) := by
  have p := surface_cont (n:=n) a u d
  have v := nearVac_cont n β β u d
  have e := path_ne hn a β u d
  have t (x y : Fin k) := near_cont (h x y) β β u d
  refine ⟨?_,?_,?_,?_⟩
  · intro ι s f g
    have q (x y : Fin k) := connected_sum p (t x y) v e s g
    simp only [impact,q]
    exact quadratic_sum c s (fun i x y => connected β (surface a u d)
      (nearby β β u d (A x y)) (nearVac n β β u d) (f i))
  · intro r L
    simp only [impact,connected_scale]
    exact quadratic_real_scale c _ r
  · intro r
    simp [impact,connected_const _ _ _ _ e,quadratic]
  · intro L m r
    have q (x y : Fin k) := connected_shift p (t x y) v e m r
    simp only [impact,q]

open LatticeDag.BoundsSplit
variable {tr : Trajectory}

theorem impact_response (D : Notes tr) (i N : ℕ) (μ : Fin 4) (W : Fin k → Word)
    (c : Fin k → ℂ) (u : ℝ) (d : ℕ) :
    (quadratic c (changes D i N μ W u d)).re =
      impact (μ-1) (tr.β i N) u d (packets D i N μ W) c (surface (μ-1) u d) := rfl

#print axioms BoundaryWords.impact_probe
#print axioms BoundaryWords.impact_response

end BoundaryWords
end
