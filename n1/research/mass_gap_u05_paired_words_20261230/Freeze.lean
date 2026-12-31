import PairedWords.Crop

/-! Make each coefficient independent of every link that is not internal to the upper half. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function GoT MeasureTheory TwistedVacuum
open LatticeGap hiding Good
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1WilsonFrameU01
open LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.Compact LatticeDag.Exchange
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open LatticeMove
variable {n : ℕ} [NeZero n] {a : Fin 4} (h : EvenBox n)
variable {J K : Type} [Fintype J] [Fintype K] {B C : Config n → Obs n}

def freeze (a : Fin 4) (U : Config n) : Config n := fun l =>
  if low a l.1 ∨ low a (advance l.1 l.2) then 1 else U l

theorem freeze_agrees (a : Fin 4) (U : Config n) : OnLinks (upper a) (freeze a U) U := by
  intro x hx μ hy
  exact if_neg (not_or.mpr ⟨hx,hy⟩)

theorem freeze_same (a : Fin 4) {U V : Config n} (hu : OnLinks (upper a) U V) :
    freeze a U = freeze a V := by
  funext e
  rcases e with ⟨x,μ⟩
  simp only [freeze]
  split
  · rfl
  · rename_i ht
    exact hu _ (not_or.mp ht).1 _ (not_or.mp ht).2

theorem chart_involution (a : Fin 4) (U : Config n) :
    (chart h a).cfg ((chart h a).cfg U) = U := by
  funext l
  rcases l with ⟨x,μ⟩
  rw [chart_link,chart_link,roll_twice]

variable {f : Config n → ℂ}

theorem inside_freeze (a : Fin 4) (f : Config n → ℂ) :
    Interior a (fun U => f (freeze a ((chart h a).cfg U))) := by
  intro U V he
  refine congrArg f (freeze_same a ?_)
  intro x hx μ hy
  rw [chart_link,chart_link]
  apply he _ _ ((roll_side h a _).mpr hx)
  rw [← roll_advance]
  exact (roll_side h a _).mpr hy

theorem cont_freeze (a : Fin 4) (hf : Continuous f) :
    Continuous (fun U => f (freeze a ((chart h a).cfg U))) := by
  apply hf.comp
  apply continuous_pi
  rintro ⟨x,μ⟩
  simp only [freeze,chart_link]
  split
  · exact continuous_const
  · exact continuous_apply _

#print axioms PairedWords.freeze
#print axioms PairedWords.freeze_agrees
#print axioms PairedWords.freeze_same
#print axioms PairedWords.chart_involution
#print axioms PairedWords.inside_freeze
#print axioms PairedWords.cont_freeze

end PairedWords
end
