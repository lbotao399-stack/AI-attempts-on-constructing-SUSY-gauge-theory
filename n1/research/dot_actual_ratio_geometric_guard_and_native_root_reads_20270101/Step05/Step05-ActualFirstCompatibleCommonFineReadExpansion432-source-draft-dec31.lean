import Step05ActualFirstCompleteThreeGridRead432
import B7ActualCorrectedHeldNativePairAndRelativeRoster432

/-! Literal compatible W callback, SAME raw MID and repaired MID
tree paths of the original commonFine. W=T_V^-1·C(T_Vs·Vs).
Only the numerical dependency is decoded here. Original selected
repair instruction/negative tests and relative-site structural
support stay explicitly registered, not cancelled by numeric equality. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualRepairedGaugeFrame851
noncomputable section
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩

/-- Both original auxiliary endpoint tree paths. W's undo frame
uses raw V, and its clipped core uses Vs with those same paths. -/
def actualFirstCommonFineTreeReads432(F:ActualAuxiliaryForestPaths N.val)(e:Link N.val):
    List(Link N.val):=
  actualRouteReads (F.root e.1) (F.route e.1) ++
  actualRouteReads (F.root (advance e.1 e.2)) (F.route (advance e.1 e.2))

/-- The genuine W numerical read structure: raw V has only the
two undo endpoint paths; repaired Vs includes stored e and both
endpoint transport paths. Same coarse Ustar crossing, if any.
No X raw-column numerical read is substituted. -/
def actualFirstCompatibleCommonFineExpansion432
    (F:ActualAuxiliaryForestPaths N.val)(L:ℕ):ActualFirstCompatibleReadExpansion432 N M where
  raw:=fun _=>∅
  midRaw:=fun e=>(actualFirstCommonFineTreeReads432 N F e).toFinset
  column:=fun _=>∅
  incoming:=fun e=>(e::actualFirstCommonFineTreeReads432 N F e).toFinset
  coarse:=fun e=>(actualFirstXCoarseRead432 (m:=M.val) L e).toFinset

end
end Step17Source.Occupied.Marked
