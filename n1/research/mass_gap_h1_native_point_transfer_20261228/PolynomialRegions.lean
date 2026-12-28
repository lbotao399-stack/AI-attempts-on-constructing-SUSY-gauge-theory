import D4Bridge.PolynomialWard
import XuGap.ActualPairWardRemote
import XuGap.ActualLocalRowFar

/-! A centered pair at separation at most d is even and local in the
enlarged ball. Translation, forming either component and subtracting
the vacuum term are operations on the same common domain. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open Real
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {S : JointSpectrum H}
    {X : ContinuumSector S Λ ι} {O : Set Momentum} {p q : Bool}
    {A B : Module.End ℂ S.resolution.smooth}

theorem poly_shift (a : LocalPolynomial X.fields O p A) (t : Momentum) :
    LocalPolynomial X.fields (translated t O) p (S.shiftCore t A) :=
  (X.carries_shift t O).polynomial a

theorem poly_ball {r : ℝ} (a : LocalPolynomial X.fields (closedBall 0 r) p A)
    (t : Momentum) :
    LocalPolynomial X.fields (closedBall t r) p (S.shiftCore t A) := by
  have h : translated t (closedBall 0 r) = closedBall t r := by
    ext u
    simp [translated,mem_closedBall,dist_eq_norm]
  rw [← h]
  exact poly_shift a t

theorem shifted_apart {r : ℝ} (t : Momentum) {x y : Spatial} (hs : 6*r < ‖y-x‖) :
    apart (closedBall (t+spaceVector x) r) (closedBall (t+spaceVector y) r) := by
  apply equal_time_balls (by rfl)
  rw [add_sub_add_left_eq_sub,← map_sub,spaceVector_norm,norm_sub_rev]
  linarith

theorem poly_center (a : LocalPolynomial X.fields O false A) :
    LocalPolynomial X.fields O false (actualCenteredCore X A) :=
  poly_sub a (LocalPolynomial.unit.scale _)

theorem poly_component {r D : ℝ} (a : LocalPolynomial X.fields (closedBall 0 r) true A)
    (b : LocalPolynomial X.fields (closedBall 0 r) true B) {d : Spatial} (hd : ‖d‖ ≤ D)
    (c : Bool) :
    LocalPolynomial X.fields (closedBall 0 (r+D)) false
      (actualCenteredPairComponent X A B d c) := by
  let U := closedBall (0:Momentum) r ∪ translated (spaceVector d) (closedBall 0 r)
  have extend {G : Module.End ℂ S.resolution.smooth}
      (k : LocalPolynomial X.fields (closedBall 0 r) true G) :
      LocalPolynomial X.fields U true (actualSpatialOdd S G 0) ∧
      LocalPolynomial X.fields U true (actualSpatialOdd S G d) := by
    refine ⟨?_,(poly_shift k _).enlarge subset_union_right⟩
    rw [actualSpatialOdd,map_zero,actualPairShiftCore_zero]
    exact k.enlarge subset_union_left
  obtain ⟨a₀,ad⟩ := extend a
  obtain ⟨b₀,bd⟩ := extend b
  have ar : LocalPolynomial X.fields U false (actualSpatialPair (S:=S) A B 0 d) :=
    (b₀.product ad).add (ad.product b₀)
  have br : LocalPolynomial X.fields U false (actualSpatialPairStar (S:=S) A B 0 d) :=
    (bd.product a₀).add (a₀.product bd)
  apply LocalPolynomial.enlarge _ (actualPairSupport_ball r D d hd)
  cases c
  · exact poly_center ((ar.add br).scale _)
  · exact poly_center ((poly_sub ar br).scale _)

#print axioms XuGap.NativeSchwartz.poly_shift
#print axioms XuGap.NativeSchwartz.poly_ball
#print axioms XuGap.NativeSchwartz.shifted_apart
#print axioms XuGap.NativeSchwartz.poly_center
#print axioms XuGap.NativeSchwartz.poly_component
end XuGap.NativeSchwartz
