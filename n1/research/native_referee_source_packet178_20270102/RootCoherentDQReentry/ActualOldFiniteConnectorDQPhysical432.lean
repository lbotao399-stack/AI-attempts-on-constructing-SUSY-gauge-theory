import ActualOldFiniteConnectorPhysicalJet432
import ActualOldPhysicalBasedBankJet432
import ActualOldDirectDQColorGaugeRebound432
/-! Actual protected DQ for arbitrary physical tangent input is a finite
connector-bank directional coefficient with endpoint velocities from the
finite based pair banks. All values and first jets are actual stored path
reads, not independently supplied derivatives. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativePathJetPrice851
open scoped Matrix BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4000
set_option maxHeartbeats 2000000
variable (N:ℕ+)[NeZero N.val]{I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "P" => ActualOldFiniteConnectorBank432 L J
local notation "Z" => FrameVec I
local notation "F" => P×(Z×Z)

theorem actualOldFiniteConnectorDQPhysical432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(b:ActualFrameInput N.val)(c:Fin 3)
    (hn:actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
      0 D.zL D.zR D.r0 L J D.axis D.member≠0):
    let Q:F→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 D.r0 D.member
    actualOldDirectProtectedColor432 N U D b c=
      actualOldNormalizedMeanDirectionalColor432 Q
        (actualOldFiniteConnectorPhysicalBankJet432 D U b 0,(D.zL,D.zR))
        (actualOldFiniteConnectorPhysicalBankJet432 D U b 1,(
          actualOldBasedVelocity432 (actualOldPhysicalBasedBankJet432 U D.rootL D.lift D.σL b 0)
            (actualOldPhysicalBasedBankJet432 U D.rootL D.lift D.σL b 1) D.zL,
          actualOldBasedVelocity432 (actualOldPhysicalBasedBankJet432 U D.rootR D.lift D.σR b 0)
            (actualOldPhysicalBasedBankJet432 U D.rootR D.lift D.σR b 1) D.zR)) c:=by
  dsimp only
  let Q:F→Mat2:=fun p=>actualOldFiniteConnectorMean432 p.1 p.2.1 p.2.2 D.r0 D.member
  let vL:=actualOldBasedVelocity432 (actualOldPhysicalBasedBankJet432 U D.rootL D.lift D.σL b 0)
    (actualOldPhysicalBasedBankJet432 U D.rootL D.lift D.σL b 1) D.zL
  let vR:=actualOldBasedVelocity432 (actualOldPhysicalBasedBankJet432 U D.rootR D.lift D.σR b 0)
    (actualOldPhysicalBasedBankJet432 U D.rootR D.lift D.σR b 1) D.zR
  let x:F:=(actualOldFiniteConnectorPhysicalBankJet432 D U b 0,(D.zL,D.zR))
  let v:F:=(actualOldFiniteConnectorPhysicalBankJet432 D U b 1,(vL,vR))
  let p:ℝ→F:=fun t=>(actualOldFiniteConnectorPhysicalBank432 D U (t • b),
    (D.zL+t • vL,D.zR+t • vR))
  have hp0:p 0=x:=by simp [p,x,actualOldFiniteConnectorPhysicalBankZero432 D U b]
  have hvL:HasDerivAt (fun t:ℝ=>D.zL+t • vL) vL 0:=by
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const vL
  have hvR:HasDerivAt (fun t:ℝ=>D.zR+t • vR) vR 0:=by
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const vR
  have hp:HasDerivAt p v 0:=(actualOldFiniteConnectorPhysicalBankOne432 D U b).prodMk (hvL.prodMk hvR)
  have hQ:∀i j,ContDiff ℝ ⊤ (fun p=>Q p i j):=
    fun i j=>actualOldFiniteConnectorMeanEntrySmooth432 D.r0 D.member i j
  have hQn:Q x≠0:=by
    dsimp [Q,x]
    rw [←actualOldFiniteConnectorPhysicalBankZero432 D U b,actualOldFiniteConnectorPhysicalMean432]
    exact hn
  have hF:∀i j,HasFDerivAt (fun w=>actualFirstProtectedNormalizedMean432 (Q w) i j)
      (fderiv ℝ (fun w=>actualFirstProtectedNormalizedMean432 (Q w) i j) x) x:=
    fun i j=>(rawTopActualNormalizedMeanAtEntrySmooth432 x Q (fun i j=>(hQ i j).contDiffAt) hQn i j).differentiableAt (by simp) |>.hasFDerivAt
  have hPath:HasDerivAt (fun t=>actualFirstProtectedNormalizedMean432 (Q (p t)))
      (actualOldNormalizedMeanDirectionalMatrix432 Q x v) 0:=by
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS]
    apply Asymptotics.isLittleOTVS_pi.mpr
    intro i
    apply Asymptotics.isLittleOTVS_pi.mpr
    intro j
    have hh:HasDerivAt (fun t=>actualFirstProtectedNormalizedMean432 (Q (p t)) i j)
      (actualOldNormalizedMeanDirectionalMatrix432 Q x v i j) 0:=(hF i j).comp_hasDerivAt_of_eq 0 hp hp0.symm
    rw [hasDerivAt_iff_hasFDerivAt,hasFDerivAt_iff_isLittleOTVS] at hh
    exact hh
  have he:(fun t=>actualFirstProtectedNormalizedMean432 (Q (p t)))=
      actualOldDirectProtectedGerm432 N U D b:=by
    funext t
    dsimp [Q,p,actualOldDirectProtectedGerm432]
    rw [actualOldFiniteConnectorPhysicalMean432]
    dsimp [vL,vR]
    rw [←actualOldPhysicalBasedVelocityJet432 N U D.rootL D.lift D.σL b D.zL,
      ←actualOldPhysicalBasedVelocityJet432 N U D.rootR D.lift D.σR b D.zR]
  rw [he] at hPath
  have hd:deriv (actualOldDirectProtectedGerm432 N U D b) 0=
      actualOldNormalizedMeanDirectionalMatrix432 Q x v:=by
    unfold deriv
    rw [(hasDerivAt_iff_hasFDerivAt.mp hPath).fderiv]
    simp
  have h0:actualOldDirectProtectedGerm432 N U D b 0=actualFirstProtectedNormalizedMean432 (Q x):=by
    rw [←he]
    change actualFirstProtectedNormalizedMean432 (Q (p 0))=_
    rw [hp0]
  change actualOldDirectProtectedColor432 N U D b c=actualOldNormalizedMeanDirectionalColor432 Q x v c
  unfold actualOldDirectProtectedColor432 actualOldNormalizedMeanDirectionalColor432
  rw [hd,h0]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldFiniteConnectorDQPhysical432
