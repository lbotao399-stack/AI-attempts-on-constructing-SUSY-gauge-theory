import ActualOldNativePhysicalWindowResidualUnified432
/-! Window roster extensionality from its actual finite patch function;
center membership is a proof, not another chosen index. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualPhysicalWindowResidual851
noncomputable section
variable {G:Type}[DecidableEq G]
theorem actualOldNativeWindowRosterPatchEq432 (O O':NativeWindowRoster G)(h:∀q,O.patch q=O'.patch q):O=O':=by
  cases O with
  | mk p hp =>
    cases O' with
    | mk q hq =>
      have he:p=q:=funext h
      subst q
      rfl
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWindowRosterPatchEq432
