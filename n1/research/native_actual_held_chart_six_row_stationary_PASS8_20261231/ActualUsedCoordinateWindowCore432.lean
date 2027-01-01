import OriginalActualSelectedGramWindowBinding851

/-! Exact output-principal restriction and its definitional marginal
identities moved unchanged out of ActualSelectedUsedCoordinateMarginal432. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.Sprint19
open scoped BigOperators
variable {I G R:Type*} [DecidableEq I] [DecidableEq G] [Fintype R]

/-- Restrict output index only, not active coordinates or the principal
compression. This is the principal marginal of full localized C. -/
def actualUsedCoordinateWindow (w:Windows I G)(S:Finset I):Windows S G where
  loc:=⟨fun i => w.loc i.val, fun i j hij => Subtype.ext (w.loc.injective hij)⟩
  active:=w.active
  patch:=fun i=>w.patch i.1
  center:=fun i=>w.center i.1
  live:=fun i=>w.live i.1

theorem actualUsedCoordinateCovariance (w:Windows I G)(S:Finset I)(A:Rows G R)
    (i j:S):
    (actualUsedCoordinateWindow w S).cov A i j=w.cov A i.1 j.1:=by
  rfl

theorem actualUsedCoordinateMean (w:Windows I G)(S:Finset I)(A:Rows G R)
    (i:S):
    (actualUsedCoordinateWindow w S).mean A i=w.mean A i.1:=by
  rfl

end Step17Source.Occupied.HardTwo
