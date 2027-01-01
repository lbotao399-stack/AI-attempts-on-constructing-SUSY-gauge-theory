import ActualOldNativeBroadChartPositiveThreshold432

/-! The fixed original broad chart constants leave a positive
small-threshold band. At fixed geometry, actual schedule data with
t→0, r→∞, N→∞ eventually satisfy all numerical threshold/radius
requirements of the physical broad-stage receiver. -/
namespace Step17Source.Occupied.Marked
open Filter
open scoped Topology
noncomputable section

theorem actualOldNativeBroadChartEventually432(L K:ℕ)(d w δF:ℝ)
    (hd:0<d)(hw:0<w)(hδF:0<δF)
    (t r:ℕ→ℝ)(N:ℕ→ℕ)
    (ht:Tendsto t atTop (𝓝 0))(htpos:∀ᶠ n in atTop,0<t n)
    (hr:Tendsto r atTop atTop)(hN:Tendsto N atTop atTop):
    ∀ᶠ n in atTop,
      0<t n ∧ t n≤actualBroadChartT432 L K d w δF ∧
      ((3+(2*L+2*K+4)/L:ℕ):ℝ)≤10*r n ∧ (6:ℝ)≤10*r n ∧
      2*(actualBroadChartD432 L K)+2<N n:=by
  have hT:=actualBroadChartT_positive432 L K d w δF hd hw hδF
  have htT:∀ᶠ n in atTop,t n<actualBroadChartT432 L K d w δF:=
    ht.eventually (gt_mem_nhds hT)
  let D:ℝ:=((3+(2*L+2*K+4)/L:ℕ):ℝ)
  have hr1:∀ᶠ n in atTop,D/10≤r n:=(tendsto_atTop.1 hr) _
  have hr2:∀ᶠ n in atTop,(6:ℝ)/10≤r n:=(tendsto_atTop.1 hr) _
  have hp:∀ᶠ n in atTop,2*(actualBroadChartD432 L K)+3≤N n:=(tendsto_atTop.1 hN) _
  filter_upwards [htpos,htT,hr1,hr2,hp] with n h0 h1 h2 h3 h4
  refine ⟨h0,h1.le,?_,?_,by omega⟩
  · change D≤10*r n
    linarith
  · linarith

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualBroadChartT_positive432
#print axioms Step17Source.Occupied.Marked.actualOldNativeBroadChartEventually432
