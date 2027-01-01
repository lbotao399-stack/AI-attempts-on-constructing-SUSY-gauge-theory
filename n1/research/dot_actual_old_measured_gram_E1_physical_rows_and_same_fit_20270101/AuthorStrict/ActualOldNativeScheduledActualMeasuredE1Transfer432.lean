import ActualOldNativeScheduledMeasuredFlatE1Transfer432
import ActualOldNativeFlatSharedSiteCore432
import ActualOldFlatProtectedMeanTangent432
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
/-- Actual original flat analytic measured DQ at the same original
shared site table's identity comparator. No unit derivative, modal,
Fourier, Gram, transfer or gradient assumption remains. -/
theorem actualOldNativeScheduledActualMeasuredE1Transfer432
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
        ∑a:ActualOldDirectCol432 N,actualOldDirectReferenceDQValue432 N (fun _=>1)
          (actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeFlatSharedSite432 T) step.hL hNM q.1) q.2 a*
          A a.1.1 (a.1.2,a.2))
    let E:=actualOldNativeRealJCurvature432 O row.σout row.cdout row.outRoot
      (actualOldNativeRealCurl432 B0)
    (actualOldUncutFlatM432 (N:=N) (M:=M) steps step row).transpose *ᵥ e=E:=by
  apply actualOldNativeScheduledMeasuredFlatE1Transfer432 J steps step hA hJ hOdd hL hK hJK hKJ
    κmin hmin hκ hκs D hNM (actualOldNativeFlatSharedSite432 T) A B0
  intro b c q
  let R:=actualFirstSharedSiteBondRecord432 N M step.L step.J (actualOldNativeFlatSharedSite432 T) step.hL hNM b
  have hz:=actualOldNativeFlatSharedRecordZero432 T step.hL hNM b
  exact actualOldDirectFlatMeasuredDQ432 N step.hL R hz.1 hz.2 q c
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledActualMeasuredE1Transfer432
