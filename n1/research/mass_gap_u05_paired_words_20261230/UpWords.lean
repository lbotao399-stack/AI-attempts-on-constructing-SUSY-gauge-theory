import PairedWords.HighSpin
import PairedWords.Ordered

/-! The same reflected word, including the coefficient of the whole word and physical list reversal. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}

variable [NeZero n] (h : EvenBox n)
variable {A : Type} [NormedRing A] [NormedAlgebra ℂ A] (F : Fermions (Slot n) A)
variable {J K : Type} [Fintype J] [Fintype K]

theorem chart_link (U : Config n) (x : Site n) (μ : Fin 4) :
    (chart h a).cfg U (x,μ) = U (roll h a x,μ) := rfl

theorem chart_mirror (U : Config n) :
    mirror a ((chart h a).cfg U) = (chart h a).cfg (mirror a U) := by
  funext e
  rcases e with ⟨x,μ⟩
  by_cases hx : μ = a
  · subst μ
    rw [mirror_normal,chart_link,chart_link,mirror_normal]
    simp only [back,roll_reflect,roll_advance]
  · rw [mirror_tangent _ _ _ hx,chart_link,chart_link,mirror_tangent _ _ _ hx,roll_reflect]

def upWord (b : Bool) (P : Observable n a J) (U : Config n) : A :=
  ∑ j, P.coeff j ((chart h a).cfg U) • ((P.rows j).map (upRow h F b)).prod

def downWord (b : Bool) (P : Observable n a J) (U : Config n) : A :=
  ∑ j, conj (P.coeff j ((chart h a).cfg (mirror a U))) •
    ((P.rows j).map (downRow h F b)).reverse.prod

theorem up_eq (b : Bool) (P : Observable n a J) (U : Config n) :
    ordered (transported (chart h a) F) b P ((chart h a).cfg U) = upWord h F b P U := by
  have e : smear (transported (chart h a) F) b = upRow h F b (a := a) :=
    funext (upRow_eq h F b)
  simp only [ordered,e,upWord]

theorem down_eq (b : Bool) (P : Observable n a J) (U : Config n) :
    reversed (transported (chart h a) F) b P ((chart h a).cfg U) = downWord h F b P U := by
  have e : theta (transported (chart h a) F) b = downRow h F b (a := a) :=
    funext (downRow_eq h F b)
  simp only [reversed,e,downWord,chart_mirror]

#print axioms PairedWords.chart_link
#print axioms PairedWords.chart_mirror
#print axioms PairedWords.upWord
#print axioms PairedWords.downWord
#print axioms PairedWords.up_eq
#print axioms PairedWords.down_eq

end PairedWords
end
