import BoundaryWords.Moved
import BoundaryWords.Interior
import ThermalWords.LocalAction

/-! A real insertion that respects gauge changes, the two halves and shifts of the chart preserves reality of the diagonal. -/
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
open LatticeMove

structure SymmetricMark (a : Fin 4) (W : Config n → ℝ) : Prop where
  continuous : Continuous W
  gauge_eq : ∀ g U, W (gauge ∅ g U) = W U
  mirror_eq : ∀ U, W (mirror a U) = W U
  move_eq : ∀ (τ : Move n) U, W (τ.cfg U) = W U

theorem mode_gauge (g : Site n → SU2) (k : ℕ) (U : Config n) :
    modeTrace k (gauge ∅ g U) = modeTrace k U := by
  simp only [cell_sum,gauge_cell]

theorem mode_mirror (a : Fin 4) (k : ℕ) (U : Config n) :
    modeTrace k (mirror a U) = modeTrace k U := by
  simp only [cell_sum,mirror_cell]
  exact Equiv.sum_comp (reversedAxis a) (fun x => modeCell k x U)

theorem cut_mark (a : Fin 4) (β u : ℝ) (d : ℕ) :
    SymmetricMark (n:=n) a (actionCut β β u d) := by
  refine ⟨cut_cont _ _ _ _ _,?_,?_,?_⟩
  · intro g U
    simp only [actionCut,sub_self,zero_mul,traceCut,mode_gauge]
  · intro U
    simp only [actionCut,sub_self,zero_mul,traceCut,mode_mirror]
  · intro τ U
    simp only [actionCut,sub_self,zero_mul,traceCut,mode_move]

theorem exp_mark {W : Config n → ℝ} (h : SymmetricMark a W) (c : ℝ) :
    SymmetricMark a (fun U => Real.exp (c*W U)) :=
  ⟨(continuous_const.mul h.continuous).rexp,
    fun _ _ => by rw [h.gauge_eq],fun _ => by rw [h.mirror_eq],fun τ _ => by rw [h.move_eq]⟩

#print axioms BoundaryWords.SymmetricMark
#print axioms BoundaryWords.mode_gauge
#print axioms BoundaryWords.mode_mirror
#print axioms BoundaryWords.cut_mark
#print axioms BoundaryWords.exp_mark

end BoundaryWords
end
