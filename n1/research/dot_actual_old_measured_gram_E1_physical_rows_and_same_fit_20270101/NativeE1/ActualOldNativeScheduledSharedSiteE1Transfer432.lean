import ActualOldNativeScheduledRootedRecordE1Transfer432
import ActualOldNativeSharedRootRecordsFromSite432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
/-- Exact original shared site geometry producer of every protected
record in physical E1. No independent root family, geometry
equalities or arbitrary gradient are supplied. -/
theorem actualOldNativeScheduledSharedSiteE1Transfer432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hNM:N.val=step.L*M.val)
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let e:InputRow (RegisteredFace N.val) (RegisteredBond M.val)→ℂ:=fun r=>match r with
      | .inl f=>actualOldNativeFlatJCurvature432 S row.σfine row.cdfine row.fineRoot
        (actualOldNativeComplexCurl432 (fun x i=>(A x i:ℂ))) f
      | .inr q=>(Real.sqrt step.κ:ℂ)*((B0 q.1.1 (q.1.2,q.2):ℂ)-
        (actualFirstRecordRootedBondLinear432
          (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1)
          (fun r=>A r.1 (r.2,q.2)):ℂ))
    let E:=actualOldNativeFlatJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeComplexCurl432 (fun y i=>(B0 y i:ℂ)))
    actualOldPhysicalComplexAction432
      (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose e=E:=
  actualOldNativeScheduledRootedRecordE1Transfer432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hNM (actualOldNativeSharedRootRecordsFromSite432 T step.hL hNM) A B0
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledSharedSiteE1Transfer432
