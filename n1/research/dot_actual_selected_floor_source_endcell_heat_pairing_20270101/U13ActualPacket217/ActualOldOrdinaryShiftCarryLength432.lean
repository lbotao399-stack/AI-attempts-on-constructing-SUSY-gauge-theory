import ActualOldOrdinaryFineShiftCarry432
import ActualOrdinaryEllCoverGeomCore432
/-! True physical common fine shift u and actual four-axis carry
distance: L |carry|_1 ≤ |u|_1+4L. Carries of the actual sixteen
classes, not independently chosen shortest representatives. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldOrdinaryShiftCarryAxisLength432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:LiftVector)(i:Fin 4):
    L*(actualOldOrdinaryFineShiftCarry432 L r u i).natAbs≤(u i).natAbs+L:=by
  let s:=actualOldOrdinaryFineShiftResidue432 L hL r u
  have h:=actualOldOrdinaryFineShiftOffset432 L hL r u i
  change actualHistAliasOffset432 L s i+(L:ℤ)*actualOldOrdinaryFineShiftCarry432 L r u i=
    actualHistAliasOffset432 L r i+u i at h
  unfold actualHistAliasOffset432 at h
  have he:(L:ℤ)*actualOldOrdinaryFineShiftCarry432 L r u i=
      u i+((r i).val-(s i).val:ℤ):=by omega
  have hs:(s i).val<L:=(s i).isLt
  have hr:(r i).val<L:=(r i).isLt
  have hab:((r i).val-(s i).val:ℤ).natAbs≤L:=by omega
  have hh:=Int.natAbs_add_le (u i) ((r i).val-(s i).val:ℤ)
  rw [←he,Int.natAbs_mul,Int.natAbs_natCast] at hh
  omega

theorem actualOldOrdinaryShiftCarryLength432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:LiftVector):
    L*actualOrdinaryEllCoverLength432 (actualOldOrdinaryFineShiftCarry432 L r u)≤
      actualOrdinaryEllCoverLength432 u+4*L:=by
  unfold actualOrdinaryEllCoverLength432
  rw [Finset.mul_sum]
  calc
    _≤∑i:Fin 4,((u i).natAbs+L):=Finset.sum_le_sum (fun i _=>actualOldOrdinaryShiftCarryAxisLength432 L hL r u i)
    _=_:=by simp [Finset.sum_add_distrib]

theorem actualOldOrdinaryShiftCarryLengthReal432(L:ℕ)(hL:0<L)(r:HistAlias L)(u:LiftVector):
    (actualOrdinaryEllCoverLength432 (actualOldOrdinaryFineShiftCarry432 L r u):ℝ)≤
      (actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)+4:=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have h:=actualOldOrdinaryShiftCarryLength432 L hL r u
  have hR:(L:ℝ)*(actualOrdinaryEllCoverLength432 (actualOldOrdinaryFineShiftCarry432 L r u):ℝ)≤
      (actualOrdinaryEllCoverLength432 u:ℝ)+4*(L:ℝ):=by exact_mod_cast h
  have hh:((actualOrdinaryEllCoverLength432 u:ℝ)+4*(L:ℝ))/(L:ℝ)=
      (actualOrdinaryEllCoverLength432 u:ℝ)/(L:ℝ)+4:=by field_simp [hLr.ne']
  -- direct denominator comparison, no natural subtraction
  rw [←hh]
  exact (le_div_iff₀ hLr).mpr (by nlinarith [show (L:ℝ)*(actualOrdinaryEllCoverLength432 (actualOldOrdinaryFineShiftCarry432 L r u):ℝ)≤
      (actualOrdinaryEllCoverLength432 u:ℝ)+4*(L:ℝ) by exact_mod_cast h])
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShiftCarryAxisLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShiftCarryLength432
#print axioms Step17Source.Occupied.Marked.actualOldOrdinaryShiftCarryLengthReal432
