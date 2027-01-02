import ActualOldNativeAuthorRatioColorItinerary432
/-! Literal target ratio route footprint. The target order, repeated
link itinerary, executed color word and two endpoint aperture reads
remain the very same Coat.chain letter. Set footprint is union over
all visited physical links (repetition never changes the label). -/
namespace YM.ConnectedActivityE6.Pulse.Itinerary
open Filter Function Lattice RG Pressure Pressure.Stores Pressure.Tube Tree Wilson Finset MeasureTheory Matrix
open Push Push.AbsoluteSums Precision Exterior Shell Channel Next.Fluctuations SectorMeasure Oriented Work.E03
open Bloch Laurent SliceRows Mask Tags Progress.StationaryScenes Green Census Work.F03 Animals Window Coat
open Step17Source.Occupied.Marked XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix Classical
noncomputable section
variable {G : Gauge} {c f : Side} {S : StepData c f} {T : Tube G S} {F : Forest S.ratio}

theorem actualRatioLinearInterior432 (n:ℕ)(i:Bond f)(p:Itinerary f (n+1)):
    linear i p=i::(actualRatioInterior432 f n p++[arrive i p]):=by
  induction n generalizing i with
  | zero=>rfl
  | succ n ih=>
    rw [linear,actualRatioInterior432,ih]
    rfl

def actualRatioTownList432 (S:StepData c f)(B m:ℕ):List (Bond f)→Support c
  | []=>∅
  | i::l=>town S B m i∪actualRatioTownList432 S B m l

theorem actualRatioVisitedList432 (S:StepData c f)(B m:ℕ)(n:ℕ)(i:Bond f)(p:Itinerary f n):
    visited S B m i p=actualRatioTownList432 S B m (linear i p):=by
  induction n generalizing i with
  | zero=>simp [visited,linear,actualRatioTownList432]
  | succ n ih=>rw [visited,linear,actualRatioTownList432,ih]

theorem actualRatioLedgerReceipt432 (S:StepData c f)(B m:ℕ)(p:Ledger f 2):
    receipt S B m 2 p=
      actualRatioTownList432 S B m
        (p.2.1::(actualRatioInterior432 f (p.1+1) p.2.2++[arrive p.2.1 p.2.2])):=by
  unfold receipt
  rw [actualRatioVisitedList432,actualRatioLinearInterior432]

theorem actualCoatChainColorRead432(X:Coat T F)(β a:ℝ)(z:Air f G)(p:Ledger f 2):
    let i:=p.2.1
    let j:=arrive i p.2.2
    let l:=actualRatioInterior432 f (p.1+1) p.2.2
    X.chain β z a p=X.aperture β z a i*X.aperture β z a j*
      ((1/2:ℝ)*∑a:G.ColorIndex,∑b:G.ColorIndex,∑u:Fin l.length→G.ColorIndex,
        z (i,a)*actualRatioChain X.plate X.shreds (i,a) (j,b) (List.ofFn (fun q=>(l.get q,u q)))*z (j,b)):=by
  intro i j l
  unfold Coat.chain Coat.qunique
  rw [actualCoatCircleColorRead432]
end
end YM.ConnectedActivityE6.Pulse.Itinerary
#print axioms YM.ConnectedActivityE6.Pulse.Itinerary.actualRatioLedgerReceipt432
#print axioms YM.ConnectedActivityE6.Pulse.Itinerary.actualCoatChainColorRead432
