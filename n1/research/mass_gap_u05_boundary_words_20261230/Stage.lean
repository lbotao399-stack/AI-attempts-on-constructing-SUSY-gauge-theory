import BoundaryWords.MarkedMatrix
import BoundaryWords.PathWeights
import BoundaryWords.Positive

/-! The unnormalized interpolated matrix is exactly a marked matrix of physical reflected fields. -/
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
variable {I : Type} [Fintype I] {X : I → Config n → Obs n} {Y : I → I → Config n → Obs n}
variable {b : Bool}

def pathMatrix (a : Fin 4) (β u : ℝ) (d : ℕ) (s : ℝ)
    (Y : I → I → Config n → Obs n) (i j : I) :=
  moment β (surface a u d) (nearby β β u d (Y i j)) s

theorem path_value (hn : EvenBox n) (a : Fin 4) (β u : ℝ) (d : ℕ) (s : ℝ)
    (P : Config n → Obs n) (U : Config n) :
    nearby β β u d P U * tiltFactor (surface a u d) s U =
      readAt true (P U) U u 0 * ((reweight β u d s U:ℂ) * (pairFactor a (s*u) d U:ℂ)) := by
  have e := measured_exact (box_even hn) zero_lt_one (P U) U u
  rw [adjusted_zero] at e
  simp only [nearby,softValue,ThermalWords.Tested,readAt,e,mul_assoc,path_factor]

omit [Fintype I] in
theorem stage_eq (hn : EvenBox n) (h : witnessed a u b X Y) (β : ℝ) (d : ℕ) (s : ℝ) :
    pathMatrix a β u d s Y =
      markedMatrix a (reweight β u d s) b (fun i => absorb a (s*u) d (X i)) β u 0 := by
  funext i j
  unfold pathMatrix moment linkRead markedMatrix
  apply integral_congr_ae
  filter_upwards with U
  rw [path_value hn,h i j U,joined_absorb,read_scale]
  ring

theorem path_real (hn : EvenBox n) (p : ∀ i, Physical a (X i)) (h : witnessed a u b X Y)
    (hb : 0 ≤ β) (hu : 0 ≤ u) (d : ℕ) (s : ℝ) (c : I → ℂ) :
    (quadratic c (pathMatrix a β u d s Y)).im = 0 := by
  rw [stage_eq hn h]
  exact physical_real hn (fun i => absorb_physical (p i) _ _) (reweight_mark _ _ _ _ _) hb hu b 0 c

#print axioms BoundaryWords.pathMatrix
#print axioms BoundaryWords.path_value
#print axioms BoundaryWords.stage_eq
#print axioms BoundaryWords.path_real

end BoundaryWords
end
