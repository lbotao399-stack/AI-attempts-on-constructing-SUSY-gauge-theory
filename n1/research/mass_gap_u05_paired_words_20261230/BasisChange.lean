import PairedWords.HighBasis

/-! Transport the frame and the generators together when reading the upper half in low coordinates. -/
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

def rollAlg (h : EvenBox n) (a : Fin 4) : Obs n →ₐ[ℂ] Obs n :=
  FreeAlgebra.lift ℂ fun i => FreeAlgebra.ι ℂ (roll h a i.1,i.2)

omit [NeZero n] in
theorem roll_slot (i : Slot n) :
    rollAlg h a (FreeAlgebra.ι ℂ i) = FreeAlgebra.ι ℂ (roll h a i.1,i.2) :=
  FreeAlgebra.lift_ι_apply _ _

theorem roll_mon (w : List (Mode n a)) :
    rollAlg h a (mon (w.map (highSlot h))) = mon (w.map lowSlot) := by
  induction w with
  | nil => simp [mon_nil]
  | cons i w ih =>
    rw [List.map_cons,List.map_cons,mon_cons,mon_cons,map_mul,ih,roll_slot]
    simp [highSlot,lowSlot,roll_twice]

omit [NeZero n] in
theorem roll_change (a : Fin 4) (g : Site n → SU2) :
    (rollAlg h a).comp (changeSlots (g ∘ roll h a)) = (changeSlots g).comp (rollAlg h a) := by
  refine FreeAlgebra.hom_ext (funext fun i => ?_)
  rcases i with ⟨x,α,c⟩
  simp only [Function.comp_apply,AlgHom.comp_apply,change_slot,map_sum,map_smul,roll_slot]

theorem roll_gauge (a : Fin 4) (g : Site n → SU2) (U : Config n) :
    (chart h a).cfg (gauge ∅ g U) = gauge ∅ (g ∘ roll h a) ((chart h a).cfg U) := by
  funext l
  rcases l with ⟨x,μ⟩
  rw [chart_link,gauge_at,gauge_at,chart_link,Function.comp_apply,Function.comp_apply,roll_advance]

#print axioms PairedWords.rollAlg
#print axioms PairedWords.roll_slot
#print axioms PairedWords.roll_mon
#print axioms PairedWords.roll_change
#print axioms PairedWords.roll_gauge

end PairedWords
end
