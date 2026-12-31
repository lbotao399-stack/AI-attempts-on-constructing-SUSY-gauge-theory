import ActualFirstLocalSameLiftLinearGap432

/-! Actual native local scalar potential on a COVER rectangle. An
appended genuine positive/negative stored unit step and the new
canonical lifted route have the same signed lift. The previous
explicit local swap program bounds the actual gradient defect by
physical fine curls, with a conservative fixed-first square count. -/
noncomputable section
namespace XuGap.ActualNativePathEdit948
open ActualNativeSignedRootedPredictor851 ActualNativeAdditiveAxialCurl851
  ActualNativeCanonicalLiftPath851 ActualFiniteSU2OverlapU01
variable {n:ℕ}[NeZero n]

def actualSignedStepLift432 : Step→LiftVector
  | .inl j=>Pi.single j 1
  | .inr j=>Pi.single j (-1)

/-- One literal signed unit step is its canonical lift route,
not an equality only modulo the physical period. -/
theorem actualCanonicalRouteUnitStep432 (s:Step):
    canonicalRoute (actualSignedStepLift432 s)=[s]:=by
  rcases s with j|j <;> fin_cases j <;>
    simp [actualSignedStepLift432,canonicalRoute,axisRoute,Pi.single_apply]

/-- The exact original canonical product same-lift witness
instantiated at one actual appended physical signed unit step. -/
theorem actualCanonicalAppendStepSameLift432 (d:LiftVector)(s:Step):
    SameLift (canonicalRoute d++[s])
      (canonicalRoute (fun μ=>d μ+actualSignedStepLift432 s μ)):=by
  rw [←actualCanonicalRouteUnitStep432 s]
  exact actualCanonicalProductSameLift d (actualSignedStepLift432 s)

/-- Actual local axial potential at chosen lifted coordinate d.
The physical source root is fixed and the true canonical path is
retained, including possible periodic crossing. -/
def actualLocalAxialPotential432 (A:Cochain n)(root:Site n)(d:LiftVector):ℝ:=
  sumSigned A root (canonicalRoute d)

/-- Exact local gradient defect. Let x be the actual endpoint of
root's canonical lifted path d. Then φ(d+s)-φ(d) is the gradient
on that same physical edge. All square controls are at genuine
recorded prefixes, with radius |p|+2|q| from the root; no global
cochain norm assumption. Every positive/negative stored edge sign
is the original native `stepVal`. -/
theorem actualLocalAxialGradientDefect432 (A:Cochain n)(root:Site n)(d:LiftVector)(s:Step)
    (D:ℝ)(hD:0≤D)
    (h:ActualLocalPrefixSquareCap432 A root
      ((canonicalRoute d++[s]).length+
        2*(canonicalRoute (fun μ=>d μ+actualSignedStepLift432 s μ)).length) D):
    |stepVal A (endSigned root (canonicalRoute d)) s-
      (actualLocalAxialPotential432 A root (fun μ=>d μ+actualSignedStepLift432 s μ)-
       actualLocalAxialPotential432 A root d)|≤
      (((canonicalRoute d++[s]).length+
        2*(canonicalRoute (fun μ=>d μ+actualSignedStepLift432 s μ)).length:ℕ):ℝ)^2*D:=by
  have hb:=actualLinearSameLiftLocal432 A root (canonicalRoute d++[s])
    (canonicalRoute (fun μ=>d μ+actualSignedStepLift432 s μ))
    (actualCanonicalAppendStepSameLift432 d s) D hD h
  rw [sumSigned_append] at hb
  unfold actualLocalAxialPotential432
  have he:sumSigned A (endSigned root (canonicalRoute d)) [s]=
      stepVal A (endSigned root (canonicalRoute d)) s:=by simp [sumSigned]
  rw [he] at hb
  calc
    _=|sumSigned A root (canonicalRoute d)+
      stepVal A (endSigned root (canonicalRoute d)) s-
      sumSigned A root (canonicalRoute (fun μ=>d μ+actualSignedStepLift432 s μ))|:=by
      congr 1
      ring
    _≤_:=hb

end XuGap.ActualNativePathEdit948
#print axioms XuGap.ActualNativePathEdit948.actualCanonicalAppendStepSameLift432
#print axioms XuGap.ActualNativePathEdit948.actualLocalAxialGradientDefect432
