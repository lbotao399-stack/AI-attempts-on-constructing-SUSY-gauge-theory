import ActualOldNativeRatioColorBlockChain432
import YM.AnalyticNext.CONNECTED_ACTIVITY_JETS_E6.Funnel
/-! Exact structural receiver for the authentic native E6 ratio
letter, whose ordered itinerary is a bond block rather than a
single scalar color. The actual Coat.plate and Coat.shreds are kept;
all intermediate and endpoint colors are summed in the original
ordered scalar chain. No old one-grid/target doubled geometry or
physical matrix equality is asserted by this structural bridge. -/
namespace YM.ConnectedActivityE6.Pulse.Itinerary
open Filter Function Lattice RG Pressure Pressure.Stores Pressure.Tube Tree Wilson Finset MeasureTheory Matrix
open Push Push.AbsoluteSums Precision Exterior Shell Channel Next.Fluctuations SectorMeasure Oriented Work.E03
open Bloch Laurent SliceRows Mask Tags Progress.StationaryScenes Green Census Work.F03 Animals Window Coat
open Step17Source.Occupied.Marked XuGap.ActualRatioHalfWeightChain851
open scoped BigOperators Matrix Classical
noncomputable section
variable {G : Gauge} {c f : Side} {S : StepData c f} {T : Tube G S} {F : Forest S.ratio}

def actualRatioInterior432 (f:Side): (n:ℕ)→Itinerary f (n+1)→List (Bond f)
  | 0,_=>[]
  | n+1,p=>next p::actualRatioInterior432 f n (after p)

theorem actualRatioInteriorLength432 (f:Side)(n:ℕ)(p:Itinerary f (n+1)):
    (actualRatioInterior432 f n p).length=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [actualRatioInterior432,ih]

theorem actualRatioColorCombo432 (A E:Mat f G)(n:ℕ)(i:Bond f)(p:Itinerary f (n+1)):
    combo i p (fun k=>if k<n then -E else A)=
      actualOldNativeRatioColorBlockChain432 A E i (arrive i p) (actualRatioInterior432 f n p):=by
  induction n generalizing i with
  | zero=>
    simp [combo,arrive,actualRatioInterior432,actualOldNativeRatioColorBlockChain432,
      actualOldNativeRatioColorBlock432,restrict]
  | succ n ih=>
    rw [combo,actualRatioInterior432,actualOldNativeRatioColorBlockChain432]
    simp only [Nat.zero_lt_succ,if_true,restrict,actualOldNativeRatioColorBlock432]
    congr 1
    have he:(fun k:ℕ=>if k+1<n+1 then -E else A)=(fun k:ℕ=>if k<n then -E else A):=by
      funext k
      simp only [Nat.add_lt_add_iff_right]
    rw [he,ih]
    rfl

/-- Literal target chain's pre-aperture color letter is the exact
original scalar ratio chain sum for the same matrix and same Air. -/
theorem actualCoatCircleColorRead432 (X:Coat T F)(n:ℕ)(i:Bond f)(p:Itinerary f (n+2))(z:Air f G):
    let l:=actualRatioInterior432 f (n+1) p
    let j:=arrive i p
    X.circle z i p=
      (1/2:ℝ)*∑a:G.ColorIndex,∑b:G.ColorIndex,∑u:Fin l.length→G.ColorIndex,
        z (i,a)*actualRatioChain X.plate X.shreds (i,a) (j,b) (List.ofFn (fun q=>(l.get q,u q)))*z (j,b):=by
  intro l j
  have he:(X.finale n)=(fun k:ℕ=>if k<n+1 then -X.shreds else X.plate):=by
    funext k
    unfold Coat.finale
    simp only [Nat.lt_add_one_iff]
  have hc:=actualRatioColorCombo432 X.plate X.shreds (n+1) i p
  rw [←he] at hc
  unfold Coat.circle
  dsimp only
  rw [hc]
  -- Use the intrinsic List.length roster instead of an independent route.
  have hh:=actualOldNativeRatioColorBlockChainRead432 X.plate X.shreds l.length l.get i j
  symm
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [←Finset.sum_mul,←Finset.mul_sum,hh]
  simp only [List.ofFn_get]
  ring
end
end YM.ConnectedActivityE6.Pulse.Itinerary
#print axioms YM.ConnectedActivityE6.Pulse.Itinerary.actualRatioColorCombo432
#print axioms YM.ConnectedActivityE6.Pulse.Itinerary.actualCoatCircleColorRead432
