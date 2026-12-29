import XuGap.OriginalU06RNLocalityTest851
noncomputable section
open Filter Topology
namespace XuGap.NativeSchwartz
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S)
def actualOriginalGraphConverges (v:ℕ→S.resolution.smooth) (w:S.resolution.smooth):Prop:=
  ∀ r,Tendsto (fun n=>S.resolution.pieces.p r (v n-w)) atTop (𝓝 0)
/-- Simultaneous approximations of one original compact test and its
literal word-tail in EVERY original energy seminorm. Uses the actual
heat-derived field graph costs, not strong convergence of unbounded
products. -/
theorem actualOriginalWordGraphStep {f:SpaceTest} {F:ℕ→SpaceTest}
    (hF:Tendsto F atTop (𝓝 f)) {v:ℕ→S.resolution.smooth} {w:S.resolution.smooth}
    (hv:actualOriginalGraphConverges (S:=S) v w):
    actualOriginalGraphConverges (S:=S)
      (fun n=>(originalU06RNFullRegister851 M (F n)).act (v n))
      ((originalU06RNFullRegister851 M f).act w):=by
  intro r
  let p:=S.resolution.pieces.p
  let s:=originalU06RNGraphOrder851 M r
  let A:=fun n=>(originalU06RNFullRegister851 M (F n)).act
  let B:=(originalU06RNFullRegister851 M f).act
  have hF0:Tendsto (fun n=>F n-f) atTop (𝓝 (0:SpaceTest)):=by simpa using hF.sub_const f
  have hC:Tendsto (fun n=>originalU06RNGraphCost851 M (F n) r) atTop
      (𝓝 (originalU06RNGraphCost851 M f r)):=
    (originalU06RNGraphCost_cont851 M r).continuousAt.tendsto.comp hF
  have hD:Tendsto (fun n=>originalU06RNGraphCost851 M (F n-f) r) atTop (𝓝 0):=by
    simpa only [originalU06RNGraphCost_zero851] using (originalU06RNGraphCost_cont851 M r).continuousAt.tendsto.comp hF0
  have hlim:Tendsto (fun n=>originalU06RNGraphCost851 M (F n) r*p s (v n-w)+
      originalU06RNGraphCost851 M (F n-f) r*p s w) atTop (𝓝 0):=by
    simpa only [mul_zero,zero_mul,add_zero] using (hC.mul (hv s)).add (hD.mul_const (p s w))
  apply squeeze_zero (fun _=>apply_nonneg _ _) _ hlim
  intro n
  have he:A n (v n)-B w=A n (v n-w)+(A n w-B w):=by rw [map_sub];abel
  change p r (A n (v n)-B w)≤_
  rw [he]
  exact (map_add_le_add _ _ _).trans (add_le_add
    (originalU06RNGraphBound851 M (F n) r (v n-w))
    (originalU06RNFieldGraphDiff851 M (F n) f r w))
#print axioms actualOriginalWordGraphStep
end XuGap.NativeSchwartz
