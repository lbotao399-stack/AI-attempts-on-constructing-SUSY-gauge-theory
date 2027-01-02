import ActualOldNativeRegisteredCarryValueLocal432
import ActualOldNativeGoodCarryCandidates432
/-! Original actual transported M_f/M_n pull of original coarse carry.
Candidate roster determined by actual physical cut, independent of
values. Every omitted coefficient identically zero. Actual local carry
and exact M paths kept; no global numerical M or fitted pull. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Matrix
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualPhysicalRowsBuild851
 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualPhysicalFlatSymbolEntry851
open scoped Matrix BigOperators
noncomputable section
set_option maxHeartbeats 1500000
variable {n m:ℕ}[NeZero n][NeZero m]
local notation "F"=>RegisteredFace n
local notation "B"=>RegisteredBond m
local notation "C"=>RegisteredFace m

def actualOldNativeRegisteredPullFineReadSet432(step:ActualOrdinaryHistoryStep)(R:ℕ)(a:InputRow F B):Finset (Link n):=
  match a with
  | .inl f=>actualOldNativeCutMixedPathReads432 step R f.1.1
  | .inr _=>∅
def actualOldNativeRegisteredPullCoarseReadSet432(step:ActualOrdinaryHistoryStep)(R:ℕ)(Ds:ℝ)(a:InputRow F B):Finset (Link m):=
  (match a with | .inl _=>∅ | .inr e=>actualOldNativeCutCanonicalPathReads432 (R/step.L) e.1.1)∪
    (actualOldNativeGoodCarryCandidates432 step R a).biUnion (fun b:CC C=>actualOldNativeRegisteredCarryReadSet432 step R Ds b.1)

theorem actualOldNativeRegisteredMValueLocal432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U' Ubar Ubar':Config n)(W W' Q Q':Config m)(R:ℕ)(Ds:ℝ)(a:InputRow F B)(b:CC C)
    (hf:∀l∈actualOldNativeRegisteredPullFineReadSet432 step R a,Ubar l=Ubar' l)
    (hc:∀l∈actualOldNativeRegisteredPullCoarseReadSet432 step R Ds a,W l=W' l):
    (registeredOrdinaryInput S step row v U Ubar W Q R).M a b=
      (registeredOrdinaryInput S step row v U' Ubar' W' Q' R).M a b:=by
  rcases a with f|e
  · exact actualOldNativeRegisteredMfValueLocal432 S step row Ubar Ubar' R f.1.1 b.1.1
      (registeredDoubledFace f.1.2 f.2.1) (registeredDoubledFace b.1.2 b.2.1) f.2.2 b.2.2 hf
  · exact actualOldNativeCanonicalGaugeValueLocal432 (restrictActualRealMomentum (actualOrdinaryMn S step row)) W W' (R/step.L)
      e.1.1 b.1.1 e.1.2 (registeredDoubledFace b.1.2 b.2.1) e.2 b.2.2
      (fun l hl=>hc l (Finset.mem_union_left _ hl))

theorem actualOldNativeRegisteredPullValueLocal432(S:ActualDiagonalPoleSplit)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (v:ActualPhysicalRowScalars)(U U' Ubar Ubar':Config n)(W W' Q Q':Config m)(R:ℕ)(Ds:ℝ)(a:InputRow F B)
    (ht:0<v.tc)(hs:0<v.rsel)(hdelay:v.rsel*Real.log (2/v.tc)≤Ds)
    (hf:∀l∈actualOldNativeRegisteredPullFineReadSet432 step R a,Ubar l=Ubar' l)
    (hc:∀l∈actualOldNativeRegisteredPullCoarseReadSet432 step R Ds a,W l=W' l):
    pull ((registeredOrdinaryInput S step row v U Ubar W Q R).eval) a=
      pull ((registeredOrdinaryInput S step row v U' Ubar' W' Q' R).eval) a:=by
  classical
  let X:=registeredOrdinaryInput S step row v U Ubar W Q R
  let Y:=registeredOrdinaryInput S step row v U' Ubar' W' Q' R
  change (∑b:CC C,X.M a b*carry X.eval b)=∑b:CC C,Y.M a b*carry Y.eval b
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb:b∈actualOldNativeGoodCarryCandidates432 step R a
  · have hM:=actualOldNativeRegisteredMValueLocal432 S step row v U U' Ubar Ubar' W W' Q Q' R Ds a b hf hc
    have hcarry:=actualOldNativeRegisteredCarryValueLocal432 S step row v U U' Ubar Ubar' W W' Q Q' R Ds ht hs hdelay b.1 b.2.1 b.2.2
      (fun l hl=>hc l (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,hb,hl⟩)))
    change X.M a b=Y.M a b at hM
    change carry X.eval b=carry Y.eval b at hcarry
    rw [hM,hcarry]
  · have hX:=actualOldNativeGoodCarryCandidateZero432 S step row v U Ubar W Q R a b hb
    have hY:=actualOldNativeGoodCarryCandidateZero432 S step row v U' Ubar' W' Q' R a b hb
    change X.M a b=0 at hX
    change Y.M a b=0 at hY
    rw [hX,hY,zero_mul,zero_mul]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMValueLocal432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredPullValueLocal432
