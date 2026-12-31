import BoundaryWords.Thickening
import BoundaryWords.Thin

/-! Outside a fixed slab the action changes by at most an exponentially decreasing error times the area. -/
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
variable {l : ℕ}

def alongFaces (a : Fin 4) (m : ℕ) (U V : Config n) :=
  ∀ x, interfaceSite a m x → ∀ μ, U (x,μ) = V (x,μ)

theorem local_edge (s : alongFaces a (2*l) U V) (h : k < l) : edgePart a k U = edgePart a k V := by
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases p : interfaceSite a k x
  · have b : sameBall k x U V :=
      fun y hy => s y (edge_wider (edge_reaches p hy) (by omega))
    rw [if_pos p,if_pos p,mode_local b le_rfl]
  · rw [if_neg p,if_neg p]

theorem thin_local (s : alongFaces a (2*l) U V) (u : ℝ) (d : ℕ) :
    thin a u d l U = thin a u d l V := by
  have e (k : ℕ) : shortPart a l k U = shortPart a l k V := by
    unfold shortPart
    split
    · exact local_edge s ‹_›
    · rfl
  simp only [thin,modeSum,e]

theorem surface_decay (hn : EvenBox n) (s : gaugeDensity β U ≠ 0)
    {β' : ℝ} (r : gaugeDensity β' V ≠ 0) (e : alongFaces a (2*l) U V) (hu : 0 ≤ u) (d : ℕ) :
    |surface a u d U - surface a u d V| ≤ 6144*u*(n:ℝ)^3 * fading^l := by
  have h := abs_sub_le (surface a u d U) (thin a u d l U) (surface a u d V)
  have b := thin_error hn r hu a d l
  rw [← thin_local e,abs_sub_comm] at b
  linarith [thin_error hn s hu a d l]

#print axioms BoundaryWords.alongFaces
#print axioms BoundaryWords.local_edge
#print axioms BoundaryWords.thin_local
#print axioms BoundaryWords.surface_decay

end BoundaryWords
end
