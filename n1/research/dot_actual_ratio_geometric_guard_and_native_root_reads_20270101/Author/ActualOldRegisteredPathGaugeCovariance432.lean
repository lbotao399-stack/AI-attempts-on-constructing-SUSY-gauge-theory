import ActualOldNativeCurvatureAdjointCovariance432
import ActualOldNativePhysicalParentMetric432

/-! Actual gauge-covariant canonical physical coefficients, preserving
the complete finite lift and original physical path cutoff. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851
open scoped BigOperators Matrix
open Matrix
noncomputable section
variable {n:ℕ}[NeZero n]
local notation "Ad" => actualOldNativeAdjointReal432

theorem actualOldGaugeTransportColorBlock432(U:Config n)(g:Site n→SU2)
    (x:Site n)(p:List Step):
    (fun a b=>gaugeTransportEntry (actualOldLocalGaugeField432 g U) x p a b)=
      Ad(g x)*(fun a b=>gaugeTransportEntry U x p a b)*(Ad(g(endSigned x p)))ᵀ:=by
  change Ad(signedTransport (actualOldLocalGaugeField432 g U) x p)=_
  rw [actualOldLocalGaugeTransport432,actualOldNativeAdjointRealMul432,
    actualOldNativeAdjointRealMul432,actualOldNativeAdjointRealInv432]
  rfl

theorem actualOldGaugePathCoefficientBlock432{A B:Type}(F:FlatSymbol A B)(U:Config n)
    (g:Site n→SU2)(R:ℕ)(z:LiftVector)(x:Site n)(p:List Step)(a:A)(b:B):
    (fun i j=>actualPrescribedGaugePathCoefficient F z (actualOldLocalGaugeField432 g U) R x p a b i j)=
      Ad(g x)*(fun i j=>actualPrescribedGaugePathCoefficient F z U R x p a b i j)*
        (Ad(g(endSigned x p)))ᵀ:=by
  by_cases h:p.length≤R
  · simp only [actualPrescribedGaugePathCoefficient,if_pos h]
    change actualPhysicalFourierCoefficient F z a b •
      (fun i j=>gaugeTransportEntry (actualOldLocalGaugeField432 g U) x p i j)=_
    rw [actualOldGaugeTransportColorBlock432]
    simp [mul_smul_comm,smul_mul_assoc]
  · simp [actualPrescribedGaugePathCoefficient,h]

theorem actualOldGaugeCanonicalCoefficientBlock432{A B:Type}(F:FlatSymbol A B)(U:Config n)
    (g:Site n→SU2)(R:ℕ)(x y:Site n)(a:A)(b:B):
    (fun i j=>actualCanonicalGaugeCoefficient F (actualOldLocalGaugeField432 g U) R x y a b i j)=
      Ad(g x)*(fun i j=>actualCanonicalGaugeCoefficient F U R x y a b i j)*(Ad(g y))ᵀ:=by
  classical
  let p:=fun u:Fin 4→Fin(2*R+1)=>canonicalRoute (boundedLiftVector R u)
  let A0:=fun u:Fin 4→Fin(2*R+1)=>
    if (p u).length≤R∧endSigned x (p u)=y then
      (actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b)•
        (fun i j=>gaugeTransportEntry U x (p u) i j) else (0:Matrix (Fin 3) (Fin 3) ℝ)
  let A1:=fun u:Fin 4→Fin(2*R+1)=>
    if (p u).length≤R∧endSigned x (p u)=y then
      (actualPhysicalFourierCoefficient F (boundedLiftVector R u) a b)•
        (fun i j=>gaugeTransportEntry (actualOldLocalGaugeField432 g U) x (p u) i j)
      else (0:Matrix (Fin 3) (Fin 3) ℝ)
  have hA:∀u,A1 u=Ad(g x)*A0 u*(Ad(g y))ᵀ:=by
    intro u
    by_cases h:(p u).length≤R∧endSigned x (p u)=y
    · simp only [A1,A0,h,if_true]
      rw [actualOldGaugeTransportColorBlock432,h.2]
      simp [mul_smul_comm,smul_mul_assoc]
    · simp [A1,A0,h]
  have hsum:∑u,A1 u=Ad(g x)*(∑u,A0 u)*(Ad(g y))ᵀ:=by
    simp only [Matrix.mul_sum,Matrix.sum_mul]
    exact Finset.sum_congr rfl (fun u _=>hA u)
  convert hsum using 1 <;> ext i j <;>
    simp [A0,A1,p,actualCanonicalGaugeCoefficient,Finset.sum_apply,Matrix.smul_apply]

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩

theorem actualOldRegisteredMixedEndpoint432(step:ActualOrdinaryHistoryStep)
    (hNM:N.val=step.L*M.val)(x:Site N.val)(y:Site M.val)(z:LiftVector)
    (hHit:registeredCellHit (nativeCenteredParent step.L x) z y):
    endSigned x (canonicalRoute (registeredMixedDisplacement step.L
      (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)) z))=
      fineCenter step.L step.hL hNM y:=by
  let Y:=fineCenter step.L step.hL hNM y
  have hp:nativeCenteredParent (m:=M.val) step.L Y=toNativeSite y:=by
    have h:=congrArg toNativeSite (fineCenterParent step.L step.hL hNM y)
    simpa [Y,physicalParent,toNativeSite_fromNativeSite] using h
  have hz:torusShift (nativeCenteredParent (m:=M.val) step.L x) z=nativeCenteredParent step.L Y:=by
    rw [hp]
    exact funext hHit
  have h:=actualOldNativeRawParentLift432 N M step.L step.hL hNM x Y z hz
  have hY:actualOldNativeCenteredOffset432 step.L Y=0:=by
    funext j
    unfold actualOldNativeCenteredOffset432 Y
    rw [fineCenterCoord]
    simp [Nat.mul_add_mod,Nat.mod_eq_of_lt (show (step.L-1)/2<step.L by have :=step.hL;omega)]
  have hr:actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)=
      actualOldNativeCenteredOffset432 step.L x:=rfl
  rw [hY] at h
  apply siteCoordInjective
  intro j
  have h0:=congrFun h j
  rw [hr]
  rw [actualOldNativeCoordEndSigned432]
  simpa [torusShift,toNativeSite,actualOldNativeCoord432,canonicalRoute_net,
    registeredMixedDisplacement,Pi.zero_apply,zero_add,add_zero] using h0

end
end Step17Source.Occupied.Marked
