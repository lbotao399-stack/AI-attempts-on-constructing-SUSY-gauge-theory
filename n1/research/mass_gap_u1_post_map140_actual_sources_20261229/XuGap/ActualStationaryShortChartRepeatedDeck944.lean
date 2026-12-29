import XuGap.ActualStationaryShortChartPhysicalForward944
import XuGap.ActualStationaryCorrectedPathRead944

/-! Repeated physical positive-edge query keys in one truly short
rooted chart have one unique lifted positive-edge base. Negative
traversal uses the actual target vertex as forward base. Thus one
deck assignment on the literal rooted lift determines every
repeated occurrence, not a separate sign per path. -/
namespace XuGap.ActualStationaryShortChartRepeatedDeck944
open XuGap.MagneticGrid
open XuGap.ActualFiniteSU2OverlapU01 (Config Site)
open XuGap.ActualMagneticSignedPaths (Step stepVector)
open XuGap.ActualNativeHaarWeights (Index)
open XuGap.ActualNativeTorusWeight (torusShift)
open XuGap.NativePTransitions947
open XuGap.ActualStationaryNativePhysicalStep948
open XuGap.ActualStationaryFixedPeriodShortChart948
noncomputable section
variable {n:ℕ} [NeZero n] {X I:Type*}

theorem actualForwardBase (v:X→FlatSite n) (x y:X) (s:Step)
    (hs:torusShift n (v x) (stepVector s)=v y):
    (forwardQuery (v x) s).1 =
      (neutralSite n).symm (v (if (turnStep s).2 then x else y)):=by
  have hh:=shift_neighbor ((neutralSite n).symm (v x)) (turnStep s)
  rw [Equiv.apply_symm_apply,turn_square,hs] at hh
  have hz:(neutralSite n).symm (v y)=neighbor ((neutralSite n).symm (v x)) (turnStep s):=by
    rw [hh,Equiv.symm_apply_apply]
  by_cases hp:(turnStep s).2=true
  · simp [forwardQuery,hp]
  · have hf:(turnStep s).2=false:=Bool.eq_false_of_not_eq_true hp
    simp only [forwardQuery,hf,Bool.false_eq_true,if_false,hz,neighbor]

def baseLabel (x y:I→X) (s:I→Step) (t:I):X:=
  if (turnStep (s t)).2 then x t else y t

def occurrenceQuery (v:X→FlatSite n) (x:I→X) (s:I→Step) (t:I):Query n:=
  forwardQuery (v (x t)) (s t)

def occurrenceDeck (p:X→Index) (D:Index→Shift) (x y:I→X) (s:I→Step) (t:I):Shift:=
  D (p (baseLabel x y s t))

theorem repeatedQuery_sameDeck (r:FlatSite n) (v:X→FlatSite n) {R:ℝ}
    (T:RootedShortChart r v R) (hshort:2*R<(n:ℝ))
    (D:Index→Shift) (x y:I→X) (s:I→Step)
    (h:∀ t,torusShift n (v (x t)) (stepVector (s t))=v (y t))
    (i j:I) (heq:occurrenceQuery v x s i=occurrenceQuery v x s j):
    occurrenceDeck T.p D x y s i=occurrenceDeck T.p D x y s j:=by
  have hv:v (baseLabel x y s i)=v (baseLabel x y s j):=by
    apply (neutralSite n).symm.injective
    have hi:=actualForwardBase v (x i) (y i) (s i) (h i)
    have hj:=actualForwardBase v (x j) (y j) (s j) (h j)
    change _=(neutralSite n).symm (v (baseLabel x y s i)) at hi
    change _=(neutralSite n).symm (v (baseLabel x y s j)) at hj
    rw [←hi,←hj]
    exact congrArg Prod.fst heq
  unfold occurrenceDeck
  exact congrArg D (T.same_vertex hshort _ _ hv)

end
end XuGap.ActualStationaryShortChartRepeatedDeck944
#print axioms XuGap.ActualStationaryShortChartRepeatedDeck944.actualForwardBase
#print axioms XuGap.ActualStationaryShortChartRepeatedDeck944.repeatedQuery_sameDeck
