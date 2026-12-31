import ActualOldOrdinaryUncutFlatPhysicalRows432
import B7ActualOldOrdinaryStationaryFullPhysicalJet432

/-! Exact original physical uncut old linear raw rows in the native
registered matrix order. Fine E1 is the actual B7 rooted old predictor
and Wilson-start ell, not centered Q1 at fixed B. Coarse curvature is
actual linear d1 and actual uncut coarse ell. This corrected companion applies the actual centered fine/coarse
coordinate translations to the native registered site before reading stationary
potentials; the original siteEquiv-only read is not valid at arbitrary cuts.
No second signed weight.
Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualSixPhysicalRows851
noncomputable section
open scoped BigOperators Matrix
variable {N M:ℕ+}{I:Type}[Fintype I][Nonempty I][DecidableEq I]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "C" => RegisteredFace M.val

def actualOldUncutCenteredFlatFineLinear432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (data:ActualOrdinaryStationaryPredictorData N M step.L step.J I)
    (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
    (A:FirstStationaryPotential N)(B0:FirstStationaryPotential M):InputRow F B→ℝ:=
  fun e=>match e with
  | .inl (p,i,a)=>if i=0 then
      actualOldOrdinaryStationaryReferenceE1 steps step row data cutF A B0
        (.inl (actualCenteredFineCoord N step.L cutF (siteEquiv N cutF p.1),p.2,a)) else
      actualOldOrdinaryStationaryReferenceE1 steps step row data cutF A B0
        (.inr (.inl (actualCenteredFineCoord N step.L cutF (siteEquiv N cutF p.1),p.2,a)))
  | .inr (b,a)=>actualOldOrdinaryStationaryReferenceE1 steps step row data cutF A B0
      (.inr (.inr (actualCenteredCoarseCoord M cutC (siteEquiv M cutC b.1),b.2,a)))

def actualOldUncutCenteredFlatCoarseLinear432
    (steps:List ActualOrdinaryHistoryStep)(step:ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
    (cutC:Paper.Lattice M)(B0:FirstStationaryPotential M):CC C→ℝ:=
  let F1:C×Fin 3→ℝ:=fun q=>actualOrdinaryStationaryF1 B0 (actualCenteredCoarseCoord M cutC (siteEquiv M cutC q.1.1),q.1.2,q.2)
  fun q=>if q.2.1=0 then Real.sqrt row.cdout*F1 (q.1,q.2.2) else
    (actualOldUncutFlatCoarseEll432 steps step row *ᵥ F1) (q.1,q.2.2)
end
end Step17Source.Occupied.Marked
