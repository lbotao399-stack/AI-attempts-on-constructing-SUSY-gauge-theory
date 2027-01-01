import ActualOldFrameAmbientVelocitySmooth432
import ActualOldDirectDQColorGaugeRebound432
import ActualOldDirectProtectedGermDerivative432
import Step05ActualOriginalNormalizedMeanGeneric432
import Step05ActualOriginalProtectedMeanSmoothCore432
/-! The original actual normalized connector right tangent is linear
in the physical input direction on its same true nonzero mean.
The actual frame velocity is the original Jacobian inverse applied
to the original ambient input differential. This is not an imposed
linearity of the Borel predictor. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualFrameCompletedProjector851 XuGap.ActualNativePathJetPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators ContDiff Topology
set_option maxHeartbeats 2500000
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I J0:Type}[Fintype I][Nonempty I][DecidableEq I][Fintype J0]
local notation "AA" => ActualFrameInput N.val
local notation "Z" => FrameVec I
def actualOldNativeFrameVelocityLinear432(U:Config N.val)(W:ActualFramePairRoutes N.val I J0)(z:Z):AA→ₗ[ℝ]Z:=
  -(((actualFrameJacobian U W 0 z)⁻¹).mulVecLin.comp (fderiv ℝ (fun a=>actualFrameY U W a z) 0).toLinearMap)
theorem actualOldNativeFrameVelocityLinearEq432(U:Config N.val)(W:ActualFramePairRoutes N.val I J0)(z:Z)(b:AA):
    actualOldNativeFrameVelocityLinear432 N U W z b=actualFirstReferenceFrameVelocity432 N U W z b:=by
  rw [←actualOldAmbientVelocityPhysical432 N U W z b]
  unfold actualOldAmbientVelocity432 actualOldNativeFrameVelocityLinear432
  rw [actualOldAmbientJacobianPhysical432,actualOldAmbientInputSlopePhysical432]
  rfl

variable {L J:ℕ}
local notation "E" => AA×(Z×Z)
variable (U:Config N.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
local notation "x" => ((0,(D.zL,D.zR)):E)
def actualOldNativeProtectedMeanBank432(az:E):Mat2:=actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
  az.1 az.2.1 az.2.2 D.r0 L J D.axis D.member
local notation "Q" => actualOldNativeProtectedMeanBank432 N U D
local notation "F" => fun az:E=>actualFirstProtectedNormalizedMean432 (Q az)
def actualOldNativeProtectedTangentLinear432:AA→ₗ[ℝ]E:=
  (LinearMap.id : AA→ₗ[ℝ]AA).prod
    ((actualOldNativeFrameVelocityLinear432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL).prod
      (actualOldNativeFrameVelocityLinear432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR))
def actualOldNativeProtectedGermDerivativeLinear432:AA→ₗ[ℝ]Mat2 where
  toFun b:=fun i j=>fderiv ℝ (fun az:E=>F az i j) x (actualOldNativeProtectedTangentLinear432 N U D b)
  map_add' b b':=by ext i j;simp
  map_smul' t b:=by ext i j;simp

theorem actualOldNativeProtectedGermDerivativeLinearEq432(b:AA)
    (hn:actualOldDirectReferencePredictorMatrix432 N U D≠0):
    actualOldNativeProtectedGermDerivativeLinear432 N U D b=
      deriv (actualOldDirectProtectedGerm432 N U D b) 0:=by
  let v:=actualOldNativeProtectedTangentLinear432 N U D b
  let p:=fun t:ℝ=>(t•b,(D.zL+t•actualFirstReferenceFrameVelocity432 N U
    (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b,D.zR+t•actualFirstReferenceFrameVelocity432 N U
    (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b))
  have h0:p 0=x:=by simp [p]
  have hp:HasDerivAt p v 0:=by
    unfold p v actualOldNativeProtectedTangentLinear432
    change HasDerivAt _ (b,(actualOldNativeFrameVelocityLinear432 N U (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b,actualOldNativeFrameVelocityLinear432 N U (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b)) 0
    rw [actualOldNativeFrameVelocityLinearEq432,actualOldNativeFrameVelocityLinearEq432]
    have hh:∀w:Z,HasDerivAt (fun t:ℝ=>t•w) w 0:=fun w=>by
      simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const w
    have hb:HasDerivAt (fun t:ℝ=>t•b) b 0:=by simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const b
    exact hb.prodMk (((hh _).const_add D.zL).prodMk ((hh _).const_add D.zR))
  have hQ:∀i j:Fin 2,ContDiffAt ℝ ⊤ (fun az:E=>Q az i j) x:=fun i j=>
    (actualOldProtectedConnectorMeanEntrySmooth432 U D.rootL D.rootR D.lift D.σL D.σR D.r0 D.axis D.member i j).contDiffAt
  have hQn:Q x≠0:=by
    intro he
    apply hn
    unfold actualOldDirectReferencePredictorMatrix432
    change actualFirstProtectedNormalizedMean432 (Q x)=0
    simp [he,actualFirstProtectedNormalizedMean432]
  have hf:∀i j:Fin 2,DifferentiableAt ℝ (fun az:E=>F az i j) x:=fun i j=>
    (rawTopActualNormalizedMeanAtEntrySmooth432 x Q hQ hQn i j).differentiableAt (by simp)
  obtain ⟨d,hd⟩:=actualOldDirectProtectedGermDerivative432 N U D b
    (actualOldDirectProtectedMeanPositive432 N U D b hn)
  have hder:deriv (actualOldDirectProtectedGerm432 N U D b) 0=d:=by
    unfold deriv
    rw [hd.hasFDerivAt.fderiv]
    simp
  rw [hder]
  ext i j
  have hline:= (hf i j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hp h0.symm
  have hline':HasDerivAt (fun t=>actualOldDirectProtectedGerm432 N U D b t i j)
      (fderiv ℝ (fun az:E=>F az i j) x v) 0:=hline
  have hentry:HasDerivAt (fun t=>actualOldDirectProtectedGerm432 N U D b t i j) (d i j) 0:=by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS] at hd ⊢
    exact (Asymptotics.isLittleOTVS_pi.mp ((Asymptotics.isLittleOTVS_pi.mp hd) i)) j
  exact hline'.deriv.symm.trans hentry.deriv

def actualOldNativeProtectedColorLinear432(c:Fin 3):AA→ₗ[ℝ]ℝ where
  toFun b:=colorCoeff (actualOldNativeProtectedGermDerivativeLinear432 N U D b*
    star (actualOldDirectReferencePredictorMatrix432 N U D)) c
  map_add' b b':=by rw [map_add,add_mul,colorCoeff_add]
  map_smul' t b:=by
    rw [map_smul]
    change colorCoeff (((t:ℂ)•actualOldNativeProtectedGermDerivativeLinear432 N U D b)*
      star (actualOldDirectReferencePredictorMatrix432 N U D)) c=_
    rw [smul_mul_assoc,colorCoeff_smul]
    rfl
theorem actualOldNativeProtectedColorLinearEq432(b:AA)(c:Fin 3)
    (hn:actualOldDirectReferencePredictorMatrix432 N U D≠0):
    actualOldNativeProtectedColorLinear432 N U D c b=actualOldDirectProtectedColor432 N U D b c:=by
  change colorCoeff (actualOldNativeProtectedGermDerivativeLinear432 N U D b * star (actualOldDirectReferencePredictorMatrix432 N U D)) c=
    colorCoeff (deriv (actualOldDirectProtectedGerm432 N U D b) 0*star (actualOldDirectProtectedGerm432 N U D b 0)) c
  rw [actualOldNativeProtectedGermDerivativeLinearEq432 N U D b hn]
  simp [actualOldDirectProtectedGerm432,actualOldDirectReferencePredictorMatrix432]
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeFrameVelocityLinearEq432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativeProtectedColorLinearEq432
