import XuGap.ActualStationaryAPStripProduct948
import XuGap.ActualStationaryReflectedDistance948

/-! Choose one fixed shortest actual physical lift per pair, before
every matrix and every history. Its length is exactly the original
physical distance, so the triangle estimate uses the actual common
weight, not an invented pair-dependent decay. -/
noncomputable section
namespace XuGap.ActualStationaryAPChosenShortest948
open scoped Matrix BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (Slot Op)
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryReflectedDistance948 XuGap.ActualStationaryReflectedEndpoint948
open XuGap.ActualStationaryAPStripProduct948 XuGap.ActualStationaryWeightedGramProduct948
variable {n:ℕ} [NeZero n]

def shortestLift (i j:Slot n):Index:=by
  classical
  exact Classical.choose (Nat.find_spec (originalLength_exists i.1 j.1))

theorem shortest_lift_spec (i j:Slot n):
    physicalEndpoint i.1 (shortestLift i j)=j.1 ∧
      indexNatLength (shortestLift i j)=originalDist i.1 j.1:=by
  classical
  exact Classical.choose_spec (Nat.find_spec (originalLength_exists i.1 j.1))

theorem shortest_lift_le (i j:Slot n) (r:Index) (hr:physicalEndpoint i.1 r=j.1):
    indexNatLength (shortestLift i j) ≤ indexNatLength r:=by
  classical
  rw [(shortest_lift_spec i j).2]
  unfold originalDist
  exact Nat.find_min' (originalLength_exists i.1 j.1) ⟨r,hr,rfl⟩

def physicalWeight (a:ℝ) (i j:Slot n):ℝ:=Real.exp (a*(originalDist i.1 j.1:ℝ))

theorem shortest_w_eq (a:ℝ):w (shortestLift (n:=n)) a=physicalWeight a:=by
  funext i j
  unfold w physicalWeight
  rw [(shortest_lift_spec i j).2]

theorem actual_shortest_strip_product (ap:Fin 4→Bool) (A B:Op n) (a b C D:ℝ)
    (hb:0≤b) (hab:b<a) (hC:0≤C) (hD:0≤D)
    (hA:bound (physicalWeight a) A C) (hB:bound (physicalWeight a) B D):
    bound (physicalWeight b) (strip ap shortestLift (A*B)-strip ap shortestLift A*strip ap shortestLift B)
      (2*Real.exp (-(a-b)*(n:ℝ)/2)*(C*D)):=by
  rw [←shortest_w_eq a] at hA hB
  rw [←shortest_w_eq b]
  exact strip_product_bound ap shortestLift (fun i j=>(shortest_lift_spec i j).1)
    shortest_lift_le A B a b C D hb hab hC hD hA hB

end XuGap.ActualStationaryAPChosenShortest948
end
#print axioms XuGap.ActualStationaryAPChosenShortest948.shortest_lift_spec
#print axioms XuGap.ActualStationaryAPChosenShortest948.shortest_lift_le
#print axioms XuGap.ActualStationaryAPChosenShortest948.actual_shortest_strip_product
