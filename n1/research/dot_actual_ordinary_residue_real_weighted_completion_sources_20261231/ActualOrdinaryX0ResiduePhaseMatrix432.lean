import ActualOrdinaryPhysicalL0AliasRead432
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! Counting-only residue bank: use the exact pre-sum first and
mean occurrence labels at one coarse parent (M=1). This is
NOT a new gauge law, measure or chart. It is the finite label
quotient by translation, retaining every true lifted read.
Its positive majorant is exactly the already registered full
physical bank at N=L, M=1. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix

def actualOrdinaryResiduePeriod432 (step:ActualOrdinaryHistoryStep):ℕ+:=⟨step.L,step.hL⟩

def actualOrdinaryX0TruePhase432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step):ℂ:=
  Complex.exp (Complex.I*∑i:Fin 4,p i*
    ((actualOrdinaryStationaryRectangleLift432 step z i:ℂ)-
       (actualOrdinaryStationaryOffset step.L x i:ℂ))/(step.L:ℂ))

def actualX0ResidueFirstPhaseSign432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (q:ActualX0FirstBankKey432 (N:=actualOrdinaryResiduePeriod432 step) step):ℂ:=
  actualX0FirstBankSign432 step q*
    actualOrdinaryX0TruePhase432 step p q.2.1 (actualX0FirstStoredEdge432 step q.1 q.2)

def actualX0ResidueMeanPhaseSign432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (q:ActualX0MeanBankKey432 (N:=actualOrdinaryResiduePeriod432 step) step):ℂ:=
  actualX0MeanBankSign432 step q*
    actualOrdinaryX0TruePhase432 step p q.2.1 (actualX0MeanStoredEdge432 step q.1 q.2)

def actualX0ResiduePhaseMatrix432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum):Matrix
    (Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4) ℂ:=
  actualPhysicalOccurrenceMatrix432 (actualX0FirstBankSource432 step)
      (actualX0FirstBankTarget432 (M:=1) step)
      (actualX0ResidueFirstPhaseSign432 step p) (actualX0FirstBankWeight432 step)-
    actualPhysicalOccurrenceMatrix432 (actualX0MeanBankSource432 step)
      (actualX0MeanBankTarget432 (M:=1) step)
      (actualX0ResidueMeanPhaseSign432 step p) (actualX0MeanBankWeight432 step)

theorem actualOrdinaryX0TruePhaseRealNorm432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (z:ActualOrdinaryStationaryRectangle432 step):
    ‖actualOrdinaryX0TruePhase432 step p x z‖=1:=by
  unfold actualOrdinaryX0TruePhase432
  rw [Complex.norm_exp]
  simp [Complex.mul_re,Complex.mul_im,Complex.div_natCast_im,hr]

theorem actualX0ResiduePhaseRealMajorant432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)
    (x:Paper.Lattice (actualOrdinaryResiduePeriod432 step))
    (e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4):
    ‖actualX0ResiduePhaseMatrix432 step p x e‖≤
      actualX0CenteredOccurrenceMajorant432 (M:=1) step x e:=by
  unfold actualX0ResiduePhaseMatrix432 actualX0CenteredOccurrenceMajorant432
  rw [Matrix.sub_apply,Matrix.add_apply]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · apply actualPhysicalOccurrenceMajorantBound432
    · unfold actualX0FirstBankWeight432; positivity
    · intro q
      unfold actualX0ResidueFirstPhaseSign432
      rw [norm_mul,actualOrdinaryX0TruePhaseRealNorm432 step p hr,mul_one]
      unfold actualX0FirstBankSign432 actualRectAxisSign432
      split <;> norm_num
  · apply actualPhysicalOccurrenceMajorantBound432
    · unfold actualX0MeanBankWeight432; positivity
    · intro q
      unfold actualX0ResidueMeanPhaseSign432
      rw [norm_mul,actualOrdinaryX0TruePhaseRealNorm432 step p hr,mul_one]
      unfold actualX0MeanBankSign432 actualRectAxisSign432
      split <;> norm_num

theorem actualX0ResidueRealSchur432 (step:ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hr:∀i,(p i).im=0)(hJ:0<step.J)
    (u:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4→ℂ):
    (∑x:Paper.Lattice (actualOrdinaryResiduePeriod432 step),‖(actualX0ResiduePhaseMatrix432 step p).mulVec u x‖^2)≤
      16*((ActualStationarySide432 step-1:ℕ):ℝ)*(ActualStationarySide432 step:ℝ)*
        ((2*step.J+6:ℕ):ℝ)^4*∑e:Paper.Lattice (actualOrdinaryResiduePeriod432 step)×Fin 4,‖u e‖^2:=by
  have hNM:(actualOrdinaryResiduePeriod432 step).val=step.L*(1:ℕ+).val:=by
    simp [actualOrdinaryResiduePeriod432]
  have h:=actualPhysicalWeightedSchurSquare432
    (actualX0ResiduePhaseMatrix432 step p)
    (actualX0CenteredOccurrenceMajorant432 (M:=1) step)
    (8*((ActualStationarySide432 step-1:ℕ):ℝ))
    (2*(ActualStationarySide432 step:ℝ)*((2*step.J+6:ℕ):ℝ)^4)
    (by positivity) (by positivity) (actualX0ResiduePhaseRealMajorant432 step p hr)
    (actualX0CenteredOccurrenceRowBound432 (M:=1) step)
    (actualX0CenteredOccurrenceColBound432 step hNM hJ) u
  exact h.trans_eq (by ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualX0ResidueRealSchur432
