import ActualOldNativeRawUniformStationary432

/-! The uniform cap is not only for a newly chosen rooted branch.
Any already chosen global based compact minimum h and any already
chosen auxiliary common-left minimum c have the same uniform
principal-angle bound after normalizing h at its actual root. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualRepairCompactAngle851 XuGap.ActualNativeQuaternionChord851
  XuGap.ActualRepairPathCompatibility851 XuGap.ActualFrameRowMinimizer851
open scoped BigOperators
noncomputable section
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

theorem actualOldAnyBasedMinUniformAngle432
    (W:I→I→J→SU2)(w:J→ℝ)(hw:∀o,0≤w o)(hs:∑o,w o=1)
    (rev:J≃J)(hWrev:∀i j o,W j i (rev o)=(W i j o)⁻¹)
    (hwrev:∀o,w (rev o)=w o)(hself:∀i o,W i i o=1)
    (h:I→SU2)(hmin:∀g,totalCost W w h≤totalCost W w g)(r:I)
    (ε:ℝ)(hε:0≤ε)(hsmall:3*ε<1)(hW:∀i j o,chord (W i j o)≤ε)
    (c:SU2)(hc:∀q:SU2,actualOldCompactMeanAngleCost432 h c≤actualOldCompactMeanAngleCost432 h q):
    ∀i,angle (c*h i)≤actualOldNativeUniformLogBound432 ε:=by
  let hr:=fun i:I=>(h r)⁻¹*h i
  let cr:=c*h r
  have hroot:hr r=1:=inv_mul_cancel _
  have hminr:∀g,totalCost W w hr≤totalCost W w g:=by
    intro g
    unfold hr
    rw [actualOldCompactCostCommonLeft432]
    exact hmin g
  have he:∀i,cr*hr i=c*h i:=by
    intro i
    unfold cr hr
    group
  have hangle:∀q:SU2,actualOldCompactMeanAngleCost432 hr cr≤actualOldCompactMeanAngleCost432 hr q:=by
    intro q
    unfold actualOldCompactMeanAngleCost432
    simp_rw [he]
    have hq:∀i,q*hr i=(q*(h r)⁻¹)*h i:=by intro i; unfold hr; group
    simp_rw [hq]
    exact hc (q*(h r)⁻¹)
  have hb:=actualOldNativeRootedMinUniformAngle432 W w hw hs rev hWrev hwrev hself
    hr hminr r hroot ε hε hsmall hW cr hangle
  intro i
  rw [←he i]
  exact hb i
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAnyBasedMinUniformAngle432
