import ActualPhysicalStationaryFrame432

noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualFrameCompletedProjector851
open scoped Matrix
variable {n:ℕ}[NeZero n]
variable {I J:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J]

/-- Literal same physical pair table in the UNROOTED frame
coordinates; only preliminary transports are absorbed into
the frame variable. The actual pair, site and weight do not
change. This is not a new sample or predictor. -/
def actualOrdinaryUnrootedFrameTable432 (W:ActualFramePairRoutes n I J):
    ActualFramePairRoutes n I J:=
  {W with preliminary:=fun _=>[]}

/-- Actual pair matrix becomes exactly the prescribed original
unrooted path from x to u, with no root read. -/
theorem actualOrdinaryUnrootedPairMatrix432 (W:ActualFramePairRoutes n I J)
    (Ubar:Config n)(a:ActualFrameInput n)(x u:I)(π:J):
    actualFramePairMatrix Ubar (actualOrdinaryUnrootedFrameTable432 W) a x u π=
    actualFramePathMatrix Ubar a (W.site x) (W.pair x u π):=by
  simp [actualFramePairMatrix,actualOrdinaryUnrootedFrameTable432,
    actualFramePathMatrix,reverseGaugeRoute]

/-- Original §9.3 uniform mean-zero frame equation with p0/2
normalization on the actual chord²/2 objective. It is the
same mean-zero stationary equation as p0-scaled actual Y,
with unchanged identity completion on constants. -/
def actualOrdinaryUniformFrameY432 (Ubar:Config n)(W:ActualFramePairRoutes n I J)
    (a:ActualFrameInput n)(z:FrameVec I):FrameVec I:=
  ((Fintype.card I:ℝ)/2) •
    (frameP *ᵥ actualFrameGradient Ubar (actualOrdinaryUnrootedFrameTable432 W)
      a (frameP *ᵥ z))+(1-frameP)*ᵥ z

/-- Uniform centered frame variables on the actual same pair
objective. Source equality to physical rooted minimizing frame
uses the actual group-product coordinate change, common-left
normalization and real protected branch uniqueness. -/
def actualOrdinaryUniformFrameObjective432 (Ubar:Config n)
    (W:ActualFramePairRoutes n I J)(a:ActualFrameInput n)(α:FrameVec I):ℝ:=
  actualFrameObjective Ubar (actualOrdinaryUnrootedFrameTable432 W) a α

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOrdinaryUnrootedPairMatrix432
