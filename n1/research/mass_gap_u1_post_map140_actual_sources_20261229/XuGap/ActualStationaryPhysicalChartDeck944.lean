import XuGap.ActualStationaryPhysicalSignedWind944
import XuGap.ActualStationaryShortChartRepeatedDeck944

/-! Actual deck coordinate of a rooted integer lift in original
physical orientation. Exact native signed source edge updates this
coordinate, and the positive forward-edge base is the source or
target vertex according to the original turned orientation. -/
namespace XuGap.ActualStationaryPhysicalChartDeck944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.NativePTransitions947
open XuGap.ActualStationaryAPOriginalSite948
open XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualStationaryAPReflectionCut948
open XuGap.ActualStationaryReflectedBandWidth948
open XuGap.ActualStationaryPhysicalSignedWind944
open XuGap.ActualStationaryFundamentalDeckWord944
open XuGap.ActualStationaryNativeFundamentalDeckWord944
open XuGap.ActualStationaryCorrectedPathRead944
local notation "AWind" => XuGap.ActualStationaryAPSpinCocycle948.wind
noncomputable section
variable {n:ℕ} [NeZero n]

theorem turnA_add_exact (p q:Index):turnA (p+q)=turnA p+turnA q:=by
  funext i
  by_cases h:i=2 <;> simp [turnA,h,add_comm]

def actualChartDeck (r:FlatSite n) (p:Index):Shift:=
  AWind (turnSite r) (turnA p)

theorem actualChartDeck_step (hn:2≤n) (r:FlatSite n) (p:Index) (A:Config n) (s:Step):
    actualChartDeck r (p+stepVector s)=
      nextDeck (actualChartDeck r p) (actualDeckEdge A (torusShift n r p) s):=by
  have hw:AWind (turnSite r) (turnA p+turnA (stepVector s))=
      AWind (turnSite r) (turnA p)+
        AWind (torusShift n (turnSite r) (turnA p)) (turnA (stepVector s)):=by
    funext i
    exact XuGap.ActualStationaryAPSpinCocycle948.wind_add _ _ _ _
  have ht:torusShift n (turnSite r) (turnA p)=turnSite (torusShift n r p):=turn_shift r p
  have hv:originalSite ((neutralSite n).symm (torusShift n r p))=turnSite (torusShift n r p):=by
    unfold originalSite
    rw [Equiv.apply_symm_apply]
  unfold actualChartDeck
  rw [turnA_add_exact,hw,ht,←hv,←actualSignedDeckWind hn A (torusShift n r p) s]
  unfold nextDeck
  split <;> simp [sub_eq_add_neg, *]

theorem actualChartDeck_positiveBase (hn:2≤n) (r:FlatSite n) (p:Index) (A:Config n) (s:Step):
    positiveBaseDeck (actualChartDeck r p) (actualDeckEdge A (torusShift n r p) s)=
      actualChartDeck r (if (turnStep s).2 then p else p+stepVector s):=by
  by_cases hs:(turnStep s).2=true
  · simp [positiveBaseDeck,actualDeckEdge,hs]
  · have hf:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hs
    simp only [hf,Bool.false_eq_true,if_false]
    rw [actualChartDeck_step hn r p A s]
    simp [positiveBaseDeck,nextDeck,actualDeckEdge,hf]

end
end XuGap.ActualStationaryPhysicalChartDeck944
#print axioms XuGap.ActualStationaryPhysicalChartDeck944.turnA_add_exact
#print axioms XuGap.ActualStationaryPhysicalChartDeck944.actualChartDeck_step
#print axioms XuGap.ActualStationaryPhysicalChartDeck944.actualChartDeck_positiveBase
