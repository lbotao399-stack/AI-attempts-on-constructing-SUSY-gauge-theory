import BoundaryWords.MeasureEdge
import BoundaryWords.Area

/-! A lower bound per interface site gives an upper bound proportional to area. Off-diagonal and complex phases are retained in the test direction. -/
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

def NegativeBudget (F : (Config n → ℝ) → ℝ) (a : Fin 4) (d : ℕ) (B : ℝ) : Prop :=
  ∀ k, 0 < k → k ≤ d →
    -(((k:ℝ)+1)*(4*(n:ℝ)^3*B)) ≤ F (edgePart a k)

def SiteBudget (F : (Config n → ℝ) → ℝ) (a : Fin 4) (d : ℕ) (B : ℝ) : Prop :=
  ∀ k, 0 < k → k ≤ d → ∀ x, interfaceSite a k x → -B ≤ F (modeCell k x)

theorem SiteBudget.total (g : SiteBudget F a d B) (hn : EvenBox n) (h : LinearProbe F)
    (p : 0 ≤ B) : NegativeBudget F a d B := by
  intro k e b
  rw [h.edge]
  calc
    _ = -(4*((k:ℝ)+1)*(n:ℝ)^3)*B := by ring
    _ ≤ -(∑ x : Site n, if interfaceSite a k x then (1:ℝ) else 0)*B :=
      mul_le_mul_of_nonneg_right (neg_le_neg (edge_area hn _ _)) p
    _ ≤ _ := by
      rw [neg_mul,Finset.sum_mul,← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun x _ => ?_
      split
      · rw [one_mul]
        exact g k e b x ‹_›
      · simp

theorem NegativeBudget.estimate (g : NegativeBudget F a d B) (h : LinearProbe F)
    (p : 0 ≤ B) (t : 0 ≤ u) : F (surface a u d) ≤ 64*u*(n:ℝ)^3*B := by
  rw [h.trace_sum]
  exact (one_sided (F:=fun k => F (edgePart a k)) (h.vanish a)
    (by positivity : 0 ≤ 4*(n:ℝ)^3*B) t g).trans_eq (by ring)

#print axioms BoundaryWords.NegativeBudget
#print axioms BoundaryWords.SiteBudget
#print axioms BoundaryWords.SiteBudget.total
#print axioms BoundaryWords.NegativeBudget.estimate

end BoundaryWords
end
