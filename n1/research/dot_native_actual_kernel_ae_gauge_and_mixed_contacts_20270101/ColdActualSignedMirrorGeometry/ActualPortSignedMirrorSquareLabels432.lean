import ActualPortSignedSquareTransportShift432
/-! Exact reflection label cases for the actual signed mirror.
A temporal square uses the adjacent basepoint and actual conjugating
link from the generic group proof; purely spatial squares are unchanged
at the reflected node. The temporal basepoint is not silently rounded
to a matter node. -/
namespace Paper
open YM YM.Lattice
noncomputable section
set_option maxHeartbeats 250000
variable {R K:Type*}[AddCommGroup R][One R][Group K]

theorem actualPortSignedMirrorSquareFirst432(U:Links R K)(y:Four R)(i j:Axis)(h:i≠j):
    travel U y ((square i j).map (·.rotate (Signed.mirror i)))=
      (U (y-step i,i))⁻¹ * (travel U (y-step i) (square i j))⁻¹ * U (y-step i,i):=by
  have hrot:((square i j).map (·.rotate (Signed.mirror i)))=[negDir i,posDir j,posDir i,negDir j]:=by
    simp [square,Step.rotate,Signed.mirror,posDir,negDir,h]
  rw [hrot]
  have hshift:=actualPortSignedSquareFirstShift432 U (y-step i) i j
  rw [show y-step i+step i=y by abel] at hshift
  exact hshift

theorem actualPortSignedMirrorSquareSecond432(U:Links R K)(y:Four R)(i j:Axis)(h:i≠j):
    travel U y ((square i j).map (·.rotate (Signed.mirror j)))=
      (U (y-step j,j))⁻¹ * (travel U (y-step j) (square i j))⁻¹ * U (y-step j,j):=by
  have hrot:((square i j).map (·.rotate (Signed.mirror j)))=[posDir i,negDir j,negDir i,posDir j]:=by
    simp [square,Step.rotate,Signed.mirror,posDir,negDir,Ne.symm h]
  rw [hrot]
  have hshift:=actualPortSignedSquareSecondShift432 U (y-step j) i j
  rw [show y-step j+step j=y by abel] at hshift
  exact hshift

theorem actualPortSignedMirrorSquareSpatial432(U:Links R K)(y:Four R)(i j t:Axis)(hi:t≠i)(hj:t≠j):
    travel U y ((square i j).map (·.rotate (Signed.mirror t)))=travel U y (square i j):=by
  congr 1
  simp [square,Step.rotate,Signed.mirror,posDir,negDir,hi,hj]
end
end Paper
#print axioms Paper.actualPortSignedMirrorSquareFirst432
#print axioms Paper.actualPortSignedMirrorSquareSecond432
#print axioms Paper.actualPortSignedMirrorSquareSpatial432
