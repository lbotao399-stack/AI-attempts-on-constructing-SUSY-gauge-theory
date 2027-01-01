import ActualOldPhysicalBorelAmbientNumeric432
import ActualOldDirectReferenceDQCore432
import ActualOldFrameExpSmooth432

/-! Actual full protected group connector and original physical
germ Borel in genuine measurable raw U and same shared logs.
No H inversion or mean normalization replaced. -/
namespace Step17Source.Occupied.HardTwo
open Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativePathJetPrice851 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators Matrix
noncomputable section
variable {K:Type*}[MeasurableSpace K]
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "A" => ActualFrameInput n
local notation "Z" => FrameVec I

theorem actualOldFrameExpBorel432(v:K→Fin 3→ℝ)(hv:Measurable v):
    Measurable (fun k=>actualFrameExp (v k)):=by
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_pi_iff.mpr
  intro j
  exact (actualFrameExpEntrySmooth432 i j).continuous.measurable.comp hv

theorem actualOldProtectedRootFrameBorel432(U:K→Config n)(a:K→A)(z:K→Z)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I)
    (hU:Measurable U)(ha:Measurable a)(hz:Measurable z):
    Measurable (fun k=>actualFirstProtectedRootFrameMatrix432 (U k) r lift σ (a k) (z k) r0 x):=by
  have h0:Measurable (fun (k:K)(c:Fin 3)=>-z k (r0,c)):=measurable_pi_iff.mpr
    (fun c=>((measurable_pi_apply (r0,c)).comp hz).neg)
  have h1:Measurable (fun (k:K)(c:Fin 3)=>z k (x,c)):=measurable_pi_iff.mpr
    (fun c=>(measurable_pi_apply (x,c)).comp hz)
  unfold actualFirstProtectedRootFrameMatrix432
  exact ((actualOldFrameExpBorel432 _ h0).mul (actualOldFrameExpBorel432 _ h1)).mul
    (actualOldPhysicalPathBorel432 r (actualOrderedLiftRoute σ (lift x)) U a hU ha)

theorem actualOldProtectedRootInverseBorel432(U:K→Config n)(a:K→A)(z:K→Z)
    (r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(r0 x:I)
    (hU:Measurable U)(ha:Measurable a)(hz:Measurable z):
    Measurable (fun k=>actualFirstProtectedRootFrameInverse432 (U k) r lift σ (a k) (z k) r0 x):=by
  have h0:Measurable (fun (k:K)(c:Fin 3)=>-z k (x,c)):=measurable_pi_iff.mpr
    (fun c=>((measurable_pi_apply (x,c)).comp hz).neg)
  have h1:Measurable (fun (k:K)(c:Fin 3)=>z k (r0,c)):=measurable_pi_iff.mpr
    (fun c=>(measurable_pi_apply (r0,c)).comp hz)
  unfold actualFirstProtectedRootFrameInverse432
  exact ((actualOldPhysicalPathBorel432 (endSigned r (actualOrderedLiftRoute σ (lift x)))
    (reverseGaugeRoute (actualOrderedLiftRoute σ (lift x))) U a hU ha).mul
    (actualOldFrameExpBorel432 _ h0)).mul (actualOldFrameExpBorel432 _ h1)

theorem actualOldProtectedConnectorMeanBorel432(U:K→Config n)(a:K→A)(zL zR:K→Z)
    (rL rR:Site n)(lift:I→LiftVector)(σL σR:FrameOrder)(r0:I)
    (L J:ℕ)(axis:Fin 4)(member:ActualFirstVariableOffsetChoice L J→I)
    (hU:Measurable U)(ha:Measurable a)(hL:Measurable zL)(hR:Measurable zR):
    Measurable (fun k=>actualFirstProtectedConnectorMean432 (U k) rL rR lift σL σR
      (a k) (zL k) (zR k) r0 L J axis member):=by
  let g:=fun k:K=>∑ d:ActualFirstVariableOffsetChoice L J,
    actualFirstProtectedRootFrameMatrix432 (U k) rL lift σL (a k) (zL k) r0 (member d)*
    actualFramePathMatrix (U k) (a k) (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
      (List.replicate L (.inl axis))*
    actualFirstProtectedRootFrameInverse432 (U k) rR lift σR (a k) (zR k) r0 (member d)
  have hg:Measurable g:=by
    unfold g
    apply Finset.measurable_sum
    intro d _
    exact ((actualOldProtectedRootFrameBorel432 U a zL rL lift σL r0 (member d) hU ha hL).mul
      (actualOldPhysicalPathBorel432
        (endSigned rL (canonicalRoute (actualFirstVariableOffset L J d)))
        (List.replicate L (.inl axis)) U a hU ha)).mul
        (actualOldProtectedRootInverseBorel432 U a zR rR lift σR r0 (member d) hU ha hR)
  exact hg.const_smul (1/(L:ℂ)^(4*J))

theorem actualOldProtectedNormalizedMeanBorel432(Q:K→Mat2)(hQ:Measurable Q):
    Measurable (fun k=>actualFirstProtectedNormalizedMean432 (Q k)):=by
  have hstar:Measurable (fun k=>star (Q k)):=continuous_star.measurable.comp hQ
  have htrace:Measurable (fun k=>Matrix.trace (star (Q k)*Q k)):=
    continuous_id.matrix_trace.measurable.comp (hstar.mul hQ)
  have hreal:Measurable (fun k=>(Matrix.trace (star (Q k)*Q k)).re/2):=
    (Complex.continuous_re.measurable.comp htrace).div_const 2
  have hrad:Measurable (fun k=>Real.sqrt ((Matrix.trace (star (Q k)*Q k)).re/2)):=
    Real.continuous_sqrt.measurable.comp hreal
  unfold actualFirstProtectedNormalizedMean432
  exact (Complex.continuous_ofReal.measurable.comp hrad).inv.smul hQ

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable {L J:ℕ}

theorem actualOldDirectReferenceGermBorel432
    (D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (U:K→Config N.val)(zL zR:K→FrameVec I)
    (hU:Measurable U)(hL:Measurable zL)(hR:Measurable zR)
    (q:ActualOldDirectCol432 N)(t:ℝ):
    Measurable (fun k=>actualOldDirectReferencePredictorGerm432 N (U k)
      {D with zL:=zL k,zR:=zR k} q t):=by
  let b:=actualOldDirectFrameInput432 N q
  let WL:=actualOrderedFrameTable D.rootL D.lift D.σL
  let WR:=actualOrderedFrameTable D.rootR D.lift D.σR
  let vL:=fun k=>actualFirstReferenceFrameVelocity432 N (U k) WL (zL k) b
  let vR:=fun k=>actualFirstReferenceFrameVelocity432 N (U k) WR (zR k) b
  have hvL:Measurable vL:=actualOldPhysicalVelocityBorel432 N WL U zL b hU hL
  have hvR:Measurable vR:=actualOldPhysicalVelocityBorel432 N WR U zR b hU hR
  have hmean:=actualOldProtectedConnectorMeanBorel432 U (fun _:K=>t • b)
    (fun k=>zL k+t • vL k) (fun k=>zR k+t • vR k) D.rootL D.rootR D.lift
    D.σL D.σR D.r0 L J D.axis D.member hU measurable_const
      (hL.add (hvL.const_smul t)) (hR.add (hvR.const_smul t))
  exact actualOldProtectedNormalizedMeanBorel432 _ hmean
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldDirectReferenceGermBorel432
