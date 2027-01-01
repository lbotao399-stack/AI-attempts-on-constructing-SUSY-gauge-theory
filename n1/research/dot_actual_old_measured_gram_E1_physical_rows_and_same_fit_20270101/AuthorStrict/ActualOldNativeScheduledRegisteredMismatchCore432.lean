import ActualOldNativeScheduledRealSharedSiteE1Transfer432
import ActualOldNativeLinearRowDiffCore432
import ActualOldRegisteredOrdinaryInputCoreUnified432
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualSixPhysicalRows851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
def actualOldNativeFlatLinearInput432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (hNM:N.val=step.L*M.val)(T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ):
    InputRow (RegisteredFace N.val) (RegisteredBond M.val)→ℝ:=fun r=>match r with
      | .inl f=>actualOldNativeRealJCurvature432 (actualOldDiagonalHistory432 steps)
        row.σfine row.cdfine row.fineRoot (actualOldNativeRealCurl432 A) f
      | .inr q=>Real.sqrt step.κ*(B0 q.1.1 (q.1.2,q.2)-
        actualFirstRecordRootedBondLinear432
          (actualFirstSharedSiteBondRecord432 N M step.L step.J T step.hL hNM q.1)
          (fun r=>A r.1 (r.2,q.2)))
def actualOldNativeFlatLinearOutput432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (B0:Site M.val→Fin 4×Fin 3→ℝ):CC (RegisteredFace M.val)→ℝ:=
   actualOldNativeRealJCurvature432 (actualOrdinaryPoleStep (actualOldDiagonalHistory432 steps) step)
      row.σout row.cdout row.outRoot (actualOldNativeRealCurl432 B0)
/-- Actual old cut physical X, uncut native real e0 on its same shared
original site record. Uses the proved full literal M0^T e0=E0, not
an assumed transfer. Local numerical weak row and read receipts are
retained exactly as in the original two-strike argument. -/
theorem actualOldNativeScheduledRegisteredMismatchCore432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)
    (hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)
    (hOdd:step.L%2=1)(hL:3≤step.L)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)
    (κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)(hκs:κmin≤step.κ)
    (D:ℝ)(hNM:N.val=step.L*M.val)
    (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
    (A:Site N.val→Fin 4×Fin 3→ℝ)(B0:Site M.val→Fin 4×Fin 3→ℝ)
    (v:ActualPhysicalRowScalars)(U Ubar:Config N.val)(W Q:Config M.val)(R:ℕ)
    (q:CC (RegisteredFace M.val))(C0 D0 E0 R0 P0:ℝ)(hE:0≤E0)(hR:0≤R0):
    let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
    let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar W Q R
    let M0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
    let e0:=actualOldNativeFlatLinearInput432 steps step row hNM T A B0
    let ec:=actualOldNativeFlatLinearOutput432 steps step row B0
    (∑p,|X.M p q|≤C0)→(∑p,|X.M p q-M0 p q|≤D0)→
    (∀p,|e0 p|≤E0)→
    (∀p,X.M p q≠0→|eAll X.eval p-e0 p|≤R0)→
    |X.eval.coarse q-ec q|≤P0→
    |(X.M.transpose *ᵥ eAll X.eval) q-X.eval.coarse q|≤D0*E0+C0*R0+P0:=by
  let row:=actualOldNativeC3CompleteScheduledRow432 J step.J κmin D
  let X:=registeredOrdinaryInput (actualOldDiagonalHistory432 steps) step row v U Ubar W Q R
  let M0:=actualOldUncutFlatM432 (N:=N) (M:=M) steps step row
  let e0:=actualOldNativeFlatLinearInput432 steps step row hNM T A B0
  let ec:=actualOldNativeFlatLinearOutput432 steps step row B0
  change (∑p,|X.M p q|≤C0)→(∑p,|X.M p q-M0 p q|≤D0)→
    (∀p,|e0 p|≤E0)→(∀p,X.M p q≠0→|eAll X.eval p-e0 p|≤R0)→
    |X.eval.coarse q-ec q|≤P0→
    |(X.M.transpose *ᵥ eAll X.eval) q-X.eval.coarse q|≤D0*E0+C0*R0+P0
  intro hC hD hF hL0 hP
  have hT:M0.transpose *ᵥ e0=ec:=
    actualOldNativeScheduledRealSharedSiteE1Transfer432 J steps step hA hJ hOdd hL hK hJK hKJ
      κmin hmin hκ hκs D hNM T A B0
  have h:=actualOldPhysicalLinearRowDiff432 X.M.transpose M0.transpose (eAll X.eval) e0 q
    C0 D0 E0 R0 hE hR hC hD hF hL0
  rw [hT] at h
  calc
    _=|(X.M.transpose *ᵥ eAll X.eval) q-ec q+(ec q-X.eval.coarse q)|:=by congr 1;ring
    _≤|(X.M.transpose *ᵥ eAll X.eval) q-ec q|+|ec q-X.eval.coarse q|:=abs_add_le _ _
    _≤D0*E0+C0*R0+P0:=by rw [abs_sub_comm (ec q) (X.eval.coarse q)];linarith
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeScheduledRegisteredMismatchCore432
