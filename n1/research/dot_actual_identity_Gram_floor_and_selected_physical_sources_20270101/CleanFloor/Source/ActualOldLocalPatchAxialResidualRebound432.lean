import ActualFirstLocalSameLiftLinearGapRebound432

/-! Actual old single-grid local axial potential and residual cochain.
Use existing literal same-cover path edit gap on actual canonical
rectangle lift. A true sufficiently large period permits consistent
lift table on the required finite patch; outside choices do not
enter the local read. No new global torus gradient assertion. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeAdditiveAxialCurl851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativePathEdit948
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldLocalAxialPotential432(A:Cochain n)(root:Site n)(lift:Site n→LiftVector)
    (x:Site n):ℝ:=
  sumSigned A root (canonicalRoute (lift x))

def actualOldLocalAxialResidual432(A:Cochain n)(root:Site n)(lift:Site n→LiftVector):Cochain n:=
  A-gradient (actualOldLocalAxialPotential432 A root lift)

theorem actualOldLocalAxialResidualRead432(A:Cochain n)(root:Site n)(lift:Site n→LiftVector)
    (e:Link n)(D:ℝ)(hD:0≤D)
    (hStart:endSigned root (canonicalRoute (lift e.1))=e.1)
    (hLift:SameLift (canonicalRoute (lift e.1)++[Sum.inl e.2])
      (canonicalRoute (lift (advance e.1 e.2))))
    (hCap:ActualLocalPrefixSquareCap432 A root
      ((canonicalRoute (lift e.1)++[Sum.inl e.2]).length+
        2*(canonicalRoute (lift (advance e.1 e.2))).length) D):
    |actualOldLocalAxialResidual432 A root lift e|≤
      (((canonicalRoute (lift e.1)++[Sum.inl e.2]).length+
        2*(canonicalRoute (lift (advance e.1 e.2))).length:ℕ):ℝ)^2*D:=by
  have h:=actualLinearSameLiftLocal432 A root
    (canonicalRoute (lift e.1)++[Sum.inl e.2]) (canonicalRoute (lift (advance e.1 e.2)))
    hLift D hD hCap
  rw [sumSigned_append,hStart] at h
  simp only [sumSigned,stepVal,add_zero] at h
  unfold actualOldLocalAxialResidual432 actualOldLocalAxialPotential432 gradient
  convert h using 2 <;> simp only [Pi.sub_apply] <;> ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldLocalAxialResidualRead432
