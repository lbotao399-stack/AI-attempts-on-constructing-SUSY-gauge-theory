import BoundaryWords.Impact
import BoundaryWords.Lower

/-! The response is a scalar sum of real directional readings of single local Chebyshev traces on the interfaces. -/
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

theorem LinearProbe.trace_sum (h : LinearProbe F) (a : Fin 4) (u : ℝ) (d : ℕ) :
    F (surface a u d) = signedRead u d (fun k => F (edgePart a k)) := by
  have t (i j : ℕ) : Continuous (fun U : Config n =>
      weightMode i * weightMode j * edgePart a (Nat.dist i j) U) :=
    continuous_const.mul (edge_cont _ _)
  unfold surface modeSum signedRead
  rw [h.scale,h.scale,h.sum _ _ (fun i _ => continuous_finset_sum _ fun j _ => t i j)]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.sum _ _ (fun j _ => t i j)]
  exact Finset.sum_congr rfl fun j _ => h.scale _ _

theorem LinearProbe.edge (h : LinearProbe F) (a : Fin 4) (k : ℕ) :
    F (edgePart a k) = ∑ x : Site n, if interfaceSite a k x then F (modeCell k x) else 0 := by
  let G (x : Site n) (U : Config n) := if interfaceSite a k x then modeCell k x U else 0
  have e (x : Site n) : Continuous (G x) := by
    unfold G
    split
    · exact mode_cont _ _
    · exact continuous_const
  refine (h.sum Finset.univ G (fun i _ => e i)).trans (Finset.sum_congr rfl fun x _ => ?_)
  unfold G
  split
  · rfl
  · exact h.const 0

theorem zero_cell (x : Site n) : modeCell 0 x = (fun _ => (12:ℝ)) := by
  funext U
  simp [modeCell,ThermalWords.harmonic,Fintype.card_prod,Matrix.one_apply]

theorem LinearProbe.vanish (h : LinearProbe F) (a : Fin 4) :
    F (edgePart a 0) = 0 := by
  simp only [h.edge,zero_cell,h.const,ite_self,Finset.sum_const_zero]

#print axioms BoundaryWords.LinearProbe.trace_sum
#print axioms BoundaryWords.LinearProbe.edge
#print axioms BoundaryWords.zero_cell
#print axioms BoundaryWords.LinearProbe.vanish

end BoundaryWords
end
