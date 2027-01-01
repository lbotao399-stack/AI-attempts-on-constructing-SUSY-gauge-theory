import ActualOldNativeScheduledRealSharedSiteE1Transfer432
import ActualOldNativeMeasuredDQMatrixAction432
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
/-- Actual measured flat DQ coefficient bank in the literal original
shared site record, not an independently fitted matrix. hMeasured
is the exact actual analytic unit derivative root, to be supplied by
the original complete pair/normalized predictor native derivative. -/
theorem actualOldNativeScheduledMeasuredFlatE1Transfer432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hNM:N.val=step.L*M.val)
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ)
    (hMeasured:∀(b:Link M.val)(c:Fin 3)(q:ActualOldDirectCol432 N),
      let R:=actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM b
      actualOldDirectReferenceDQValue432 N (fun _=>1) R c q=
        actualFirstRecordRootedBondLinear432 R (fun e=>actualOldDirectFrameInput432 N q (e,c))):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let S:=actualOldDiagonalHistory432 steps
    let O:=actualOrdinaryPoleStep S step
    let e:InputRow (RegisteredFace N.val) (RegisteredBond M.val)→ℝ:=fun r=>match r with
      | .inl f=>actualOldNativeRealJCurvature432 S row.σfine row.cdfine row.fineRoot
        (actualOldNativeRealCurl432 A) f
      | .inr q=>Real.sqrt step.κ*(B0 q.1.1 (q.1.2,q.2)-
        ∑a:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1)
          (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1) q.2 a*
          A a.1.1 (a.1.2,a.2))
    let E:=actualOldNativeRealJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeRealCurl432 B0)
    (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose *ᵥ e=E:=by
  let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
  have h:=actualOldNativeScheduledRealSharedSiteE1Transfer432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hNM T A B0
  have hAct:(fun r:InputRow (RegisteredFace N.val) (RegisteredBond M.val)=>match r with
      | .inl f=>actualOldNativeRealJCurvature432 (actualOldDiagonalHistory432 steps)
        row.σfine row.cdfine row.fineRoot (actualOldNativeRealCurl432 A) f
      | .inr q=>Real.sqrt step.κ*(B0 q.1.1 (q.1.2,q.2)-
        ∑a:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1)
          (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1) q.2 a*
          A a.1.1 (a.1.2,a.2)))=
      (fun r=>match r with
      | .inl f=>actualOldNativeRealJCurvature432 (actualOldDiagonalHistory432 steps)
        row.σfine row.cdfine row.fineRoot (actualOldNativeRealCurl432 A) f
      | .inr q=>Real.sqrt step.κ*(B0 q.1.1 (q.1.2,q.2)-
        actualFirstRecordRootedBondLinear432
          (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1)
          (fun r=>A r.1 (r.2,q.2)))):=by
    funext r
    cases r with
    | inl f=>rfl
    | inr q=>
      dsimp only
      rw [actualOldNativeMeasuredDQMatrixAction432
        (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1)
        (fun a=>A a.1.1 (a.1.2,a.2)) q.2 (hMeasured q.1 q.2)]
  dsimp only
  rw [hAct]
  exact h
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledMeasuredFlatE1Transfer432
