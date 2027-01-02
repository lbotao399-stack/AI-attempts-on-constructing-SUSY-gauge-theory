import ActualOldNativeCorrectedRoleMembership432
import ActualOldNativeCorrectedAlignedRoleLocal432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualRepairReferenceCell851
  XuGap.ActualRepairCompatiblePair851
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096
variable {n m:ℕ}[NeZero n][NeZero m]

/-- True values of the complete physical role token. Site roles
are fixed addresses, not extra physical variables. -/
def actualOldNativeCorrectedRoleValue432(V:Config n)(p:ActualOldNativeHeldPair432 n m):
    ActualOldCorrectedPhysicalRead432 n m→SU2
  | .inr e=>p.Vf e
  | .inl (.raw e)=>V e
  | .inl (.column e)=>p.Vcolumn e
  | .inl (.incoming e)=>p.Vstar e
  | .inl (.coarse e)=>p.Ustar e
  | .inl (.fineSite _)=>1
  | .inl (.coarseSite _)=>1

theorem actualOldNativeCorrectedRoleValueLocal432
    (role:List (ActualOldCorrectedPhysicalRead432 n m))(V V':Config n)(p q:ActualOldNativeHeldPair432 n m)
    (hRaw:∀e,Sum.inl (.raw e)∈role→V e=V' e)
    (hCol:∀e,Sum.inl (.column e)∈role→p.Vcolumn e=q.Vcolumn e)
    (hInc:∀e,Sum.inl (.incoming e)∈role→p.Vstar e=q.Vstar e)
    (hCoarse:p.Ustar=q.Ustar)
    (hAligned:∀e,Sum.inr e∈role→p.Vf e=q.Vf e)
    (e:ActualOldCorrectedPhysicalRead432 n m)(he:e∈role):
    actualOldNativeCorrectedRoleValue432 V p e=actualOldNativeCorrectedRoleValue432 V' q e:=by
  cases e with
  | inr e=>exact hAligned e he
  | inl e=>cases e with
    | raw e=>exact hRaw e he
    | column e=>exact hCol e he
    | incoming e=>exact hInc e he
    | coarse e=>exact congrFun hCoarse e
    | fineSite _=>rfl
    | coarseSite _=>rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeCorrectedRoleValueLocal432
