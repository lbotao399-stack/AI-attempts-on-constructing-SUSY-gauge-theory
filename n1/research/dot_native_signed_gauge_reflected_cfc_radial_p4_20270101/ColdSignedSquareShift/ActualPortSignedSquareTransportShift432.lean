import YM.Lattice.Path
import Mathlib.Tactic.Group
/-! The actual temporal signed-reflected square is NOT the forward
square at the same node: it is the inverse transported from the
neighboring fine basepoint by the actual temporal link. This exact
identity preserves the half-spacing basepoint shift, which requires
separate analytic comparison in a continuum claim. -/
namespace Paper
open YM YM.Lattice
noncomputable section
set_option maxHeartbeats 350000
variable {R K:Type*}[AddCommGroup R][One R][Group K]
theorem actualPortSignedSquareFirstShift432(U:Links R K)(z:Four R)(i j:Axis):
    travel U (z+step i) [negDir i,posDir j,posDir i,negDir j]=
      (U (z,i))⁻¹ * (travel U z (square i j))⁻¹ * U (z,i):=by
  let w:Walk:=[posDir j,posDir i,negDir j]
  have hw:stop z w=z+step i:=by simp [w,stop] <;> abel
  have hr:reverse (square i j)=w++[negDir i]:=rfl
  have h:=travel_reverse (square i j) U z
  rw [square_stop,hr,travel_append,hw] at h
  have h1:travel U (z+step i) [negDir i]=(U (z,i))⁻¹:=by simp [travel,sub_eq_add_neg]
  rw [h1] at h
  change travel U (z+step i) ([negDir i]++w)=_
  rw [travel_append,h1,show stop (z+step i) [negDir i]=z by simp [stop]]
  rw [←h]
  group

theorem actualPortSignedSquareSecondShift432(U:Links R K)(z:Four R)(i j:Axis):
    travel U (z+step j) [posDir i,negDir j,negDir i,posDir j]=
      (U (z,j))⁻¹ * (travel U z (square i j))⁻¹ * U (z,j):=by
  let w:Walk:=[posDir i,negDir j,negDir i]
  have hw:stop (z+step j) w=z:=by simp [w,stop] <;> abel
  have hr:reverse (square i j)=[posDir j]++w:=rfl
  have h:=travel_reverse (square i j) U z
  rw [square_stop,hr,travel_append] at h
  have h1:travel U z [posDir j]=U (z,j):=by simp [travel]
  rw [h1,show stop z [posDir j]=z+step j by rfl] at h
  change travel U (z+step j) (w++[posDir j])=_
  rw [travel_append,hw,h1,←h]
  group
end
end Paper
#print axioms Paper.actualPortSignedSquareFirstShift432
#print axioms Paper.actualPortSignedSquareSecondShift432
