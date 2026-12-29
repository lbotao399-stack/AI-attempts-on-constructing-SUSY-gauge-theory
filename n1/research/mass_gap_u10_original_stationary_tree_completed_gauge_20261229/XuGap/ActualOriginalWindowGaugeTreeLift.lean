import XuGap.ActualOriginalWindowGaugeTreeKernel
namespace XuGap
noncomputable section
/-- Literal original tree-gauge correction built from the same
oriented path to the root in each actual tree cell. If df on an
edge s→parent(s) is φ(parent(s))−φ(s), then v+dfφ vanishes on
that tree bond. No independent root potential. -/
def actualWindowGaugeTreeLift {Site Root Bond:Type}
    (rt:Site→Root) (path:Site→List Bond) (v:Bond→ℝ) (f:Root→ℝ) (s:Site):ℝ:=
  f (rt s)+((path s).map v).sum
theorem actualWindowGaugeTreeLift_edge {Site Root Bond:Type}
    (rt:Site→Root) (path:Site→List Bond) (v:Bond→ℝ) (f:Root→ℝ)
    (s t:Site) (b:Bond) (hr:rt s=rt t) (hp:path s=b::path t):
    v b + (actualWindowGaugeTreeLift rt path v f t-actualWindowGaugeTreeLift rt path v f s)=0:=by
  simp [actualWindowGaugeTreeLift,hr,hp]
theorem actualWindowGaugeTreeLift_root {Site Root Bond:Type}
    (rt:Site→Root) (path:Site→List Bond) (v:Bond→ℝ) (f:Root→ℝ)
    (site:Root→Site) (r:Root) (hr:rt (site r)=r) (hp:path (site r)=[]):
    actualWindowGaugeTreeLift rt path v f (site r)=f r:=by
  simp [actualWindowGaugeTreeLift,hr,hp]
theorem actualWindowGaugeTreeLift_split {Site Root Bond:Type}
    (rt:Site→Root) (path:Site→List Bond) (v:Bond→ℝ) (f:Root→ℝ) (s:Site):
    actualWindowGaugeTreeLift rt path v f s=actualWindowGaugeTreeLift rt path v 0 s+f (rt s):=by
  simp [actualWindowGaugeTreeLift,add_comm]
#print axioms actualWindowGaugeTreeLift_edge
#print axioms actualWindowGaugeTreeLift_root
#print axioms actualWindowGaugeTreeLift_split
end
end XuGap
