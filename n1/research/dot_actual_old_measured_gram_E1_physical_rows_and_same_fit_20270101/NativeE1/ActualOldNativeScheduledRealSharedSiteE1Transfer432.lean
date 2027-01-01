import ActualOldNativeScheduledSharedSiteE1Transfer432
import ActualOldNativeRealE1Core432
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
/-- Literal real complete uncut registered physical row and original
shared site root response, M^T e1=E1; no complex test assumption. -/
theorem actualOldNativeScheduledRealSharedSiteE1Transfer432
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
    let e:InputRow (RegisteredFace N.val) (RegisteredBond M.val)→ℝ:=fun r=>match r with
      | .inl f=>actualOldNativeRealJCurvature432 S row.σfine row.cdfine row.fineRoot
        (actualOldNativeRealCurl432 A) f
      | .inr q=>Real.sqrt step.κ*(B0 q.1.1 (q.1.2,q.2)-
        actualFirstRecordRootedBondLinear432
          (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1)
          (fun r=>A r.1 (r.2,q.2)))
    let E:=actualOldNativeRealJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeRealCurl432 B0)
    (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose *ᵥ e=E:=by
  let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
  have h:=actualOldNativeScheduledSharedSiteE1Transfer432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hNM T A B0
  dsimp only at h ⊢
  funext f
  apply Complex.ofReal_injective
  unfold Matrix.mulVec dotProduct
  push_cast
  rw [actualOldNativeRealJCurvatureCast432]
  have he:=congrFun h f
  unfold actualOldPhysicalComplexAction432 at he
  convert he using 1
  apply Finset.sum_congr rfl
  intro r _
  congr 1
  cases r with
  | inl q=>exact actualOldNativeRealJCurvatureCast432 _ _ _ _ A q
  | inr q=>push_cast; rfl
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRealSharedSiteE1Transfer432
