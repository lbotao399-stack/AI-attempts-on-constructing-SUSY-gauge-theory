import ActualOldAmbientProtectedDQCompact432
import ActualOldDirectReferenceDQCore432

/-! Exact actual direct physical DQ value equals joint ambient differential
evaluated on literal implicit velocities. The matrix derivative is recovered in
the original TVS through coordinate little-o, not a different matrix norm. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851 XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix BigOperators ContDiff Topology
noncomputable section
variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{L J:ℕ}
local notation "A"=>ActualFrameInput N.val
local notation "Z"=>FrameVec I
local notation "G"=>ActualOldFrameAmbient432 N.val
local notation "F"=>G×(A×(Z×Z))

theorem actualOldAmbientProtectedDQPhysical432(U:Config N.val)
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)(q:ActualOldDirectCol432 N)(c:Fin 3)
    (hn:actualFirstProtectedConnectorMean432 U D.rootL D.rootR D.lift D.σL D.σR
      0 D.zL D.zR D.r0 L J D.axis D.member≠0):
    let Q:F→Mat2:=fun p=>actualOldAmbientProtectedConnectorMean432 p.1 D.rootL D.rootR D.lift D.σL D.σR
      p.2.1 p.2.2.1 p.2.2.2 D.r0 L J D.axis D.member
    let b:=actualOldDirectFrameInput432 N q
    actualOldDirectReferenceDQValue432 N U D c q=
      actualOldNormalizedMeanDirectionalColor432 Q (actualOldFrameAmbientPhysical432 U,(0,(D.zL,D.zR)))
      (0,(b,(actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U)
        (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b,
        actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U)
        (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b))) c:=by
  dsimp only
  let Q:F→Mat2:=fun p=>actualOldAmbientProtectedConnectorMean432 p.1 D.rootL D.rootR D.lift D.σL D.σR
      p.2.1 p.2.2.1 p.2.2.2 D.r0 L J D.axis D.member
  let b:=actualOldDirectFrameInput432 N q
  let vL:=actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U)
    (actualOrderedFrameTable D.rootL D.lift D.σL) D.zL b
  let vR:=actualOldAmbientVelocity432 (actualOldFrameAmbientPhysical432 U)
    (actualOrderedFrameTable D.rootR D.lift D.σR) D.zR b
  let x:F:=(actualOldFrameAmbientPhysical432 U,(0,(D.zL,D.zR)))
  let v:F:=(0,(b,(vL,vR)))
  let p:ℝ→F:=fun t=>x+t • v
  have hp0:p 0=x:=by simp [p]
  have hp:HasDerivAt p v 0:=by
    unfold p
    rw [hasDerivAt_const_add_iff]
    simpa using (hasDerivAt_id (𝕜:=ℝ) 0).smul_const v
  have hQ:∀i j,ContDiff ℝ ⊤ (fun p=>Q p i j):=
    fun i j=>actualOldAmbientProtectedConnectorMeanEntrySmooth432 D.rootL D.rootR D.lift D.σL D.σR D.r0 D.axis D.member i j
  have hQn:Q x≠0:=by
    dsimp [Q,x]
    rw [actualOldAmbientProtectedConnectorMeanPhysical432]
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
      actualOldDirectReferencePredictorGerm432 N U D q:=by
    funext t
    dsimp [Q,p,x,v,vL,vR,b,actualOldDirectReferencePredictorGerm432]
    simp only [smul_zero,add_zero,zero_add]
    rw [actualOldAmbientProtectedConnectorMeanPhysical432,
      actualOldAmbientVelocityPhysical432,actualOldAmbientVelocityPhysical432]
  rw [he] at hPath
  have hd:deriv (actualOldDirectReferencePredictorGerm432 N U D q) 0=
      actualOldNormalizedMeanDirectionalMatrix432 Q x v:=by
    unfold deriv
    rw [(hasDerivAt_iff_hasFDerivAt.mp hPath).fderiv]
    simp
  change actualOldDirectReferenceDQValue432 N U D c q=actualOldNormalizedMeanDirectionalColor432 Q x v c
  unfold actualOldDirectReferenceDQValue432 actualOldNormalizedMeanDirectionalColor432
  rw [hd]
  dsimp [actualOldDirectReferencePredictorMatrix432,Q,x]
  rw [actualOldAmbientProtectedConnectorMeanPhysical432]
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAmbientProtectedDQPhysical432
