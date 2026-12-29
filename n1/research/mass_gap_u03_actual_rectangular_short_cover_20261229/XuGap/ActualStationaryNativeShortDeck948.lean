import XuGap.ActualStationaryFixedPeriodPathChart948
import XuGap.ActualStationaryNativeColorDeck948

/-! The literal actual one-plane adjoint deck has one common
root frame on every truly short joined list, including all
additional query edges. No net-displacement shortcut for a
long path is assumed. Fundamental central correction must
still be done before every fundamental selector. -/
noncomputable section
namespace XuGap.ActualStationaryNativeShortDeck948
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryNativeColorDeck948
open XuGap.ActualStationaryFixedPeriodPathChart948
open XuGap.ActualStationaryFixedPeriodShortChart948
variable {n:ℕ} [NeZero n] {I:Type*}

theorem actual_short_edge_deck {root:Site n} {v:I → Site n} {D E:ℝ}
    (T:TreePathRoster root v D) (hshort:2*D+E < (n:ℝ))
    (i j:I) (r:Index) (h:torusShift n (v i) r=v j) (he:indexLength r≤E):
    deckAt root (T.path i).sum * deckAt (v i) r=deckAt root (T.path j).sum:=by
  have hr:=T.chart.endpoint i
  change torusShift n root (T.path i).sum=v i at hr
  rw [←hr,←deckAt_cocycle,T.edge_exact hshort i j r h he]

end XuGap.ActualStationaryNativeShortDeck948
end
#print axioms XuGap.ActualStationaryNativeShortDeck948.actual_short_edge_deck
