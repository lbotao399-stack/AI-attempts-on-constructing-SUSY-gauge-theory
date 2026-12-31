import B7ActualOldFixedWindowStructuralNumericReadAgreement432
import ActualSelectedUsedCoordinateMarginal432

/-! Original local physical Used reindex across two complete
global samples. The global active subtype may differ outside
this component. Rebind its genuine same physical Used locations
and own patches; compare active masks ONLY on their physical
window union and selected rows/offsets there. No equality of
global active sets, no independent fitted covariance. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19
open scoped Matrix BigOperators
noncomputable section
variable {I1 I2 J G R:Type}[Fintype J][DecidableEq J][DecidableEq G][Fintype G][Fintype R]
variable (w1:Windows I1 G)(w2:Windows I2 G)
variable (e1:J↪I1)(e2:J↪I2)

def actualOldLocalWindowReindex432 {I J G:Type}(w:Windows I G)(e:J↪I):Windows J G where
  loc:=e.trans w.loc
  active:=w.active
  patch:=fun i=>w.patch (e i)
  center:=fun i=>w.center (e i)
  live:=fun i=>w.live (e i)

theorem actualOldLocalWindowCovReindex432 {I J:Type}(w:Windows I G)(e:J↪I)
    (A:Rows G R)(i j:J):
    (actualOldLocalWindowReindex432 w e).cov A i j=w.cov A (e i) (e j):=rfl

theorem actualOldLocalWindowMeanReindex432 {I J:Type}(w:Windows I G)(e:J↪I)
    (A:Rows G R)(i:J):
    (actualOldLocalWindowReindex432 w e).mean A i=w.mean A (e i):=rfl

/-- Common fixed physical index, same own patch, and common
local active predicate. This is the actual geometry receipt
from complete original seed/selector/window reads. Neither
same side nor equal cardinal by itself is sufficient. -/
structure ActualOldLocalWindowGeometry432 where
  loc:∀i:J,w1.loc (e1 i)=w2.loc (e2 i)
  patch:∀i:J,w1.patch (e1 i)=w2.patch (e2 i)
  active:∀i:J,∀q∈w1.patch (e1 i),q∈w1.active↔q∈w2.active

variable (geo:ActualOldLocalWindowGeometry432 w1 w2 e1 e2)
variable (A P:Rows G R)

/-- Exact local selected physical row agreement on common
window coordinates. The geometric possible incidence and
all actual L/f physical reads supply these inequalities.
Here offset needed only on genuine structurally possible
nonzero column; no numerical read roster can depend on this
simplifying arithmetic test. -/
structure ActualOldLocalSelectedRowAgreement432 where
  linear:∀i:J,∀q∈w1.patch (e1 i),∀r:R,w1.coeff A r q=w2.coeff P r q
  offset:∀i:J,∀q∈w1.patch (e1 i),∀r:R,w1.coeff A r q≠0→A.f r=P.f r

def actualOldLocalWindowPatchEquiv432(i:J):
    (w1.patch (e1 i))≃(w2.patch (e2 i)):=
  Equiv.subtypeEquivRight (fun q=>by rw [geo.patch i])

variable (rows:ActualOldLocalSelectedRowAgreement432 w1 w2 e1 e2 A P)

/-- Compare the actual finite principal matrices by the exact
physical-column equivalence (not a new window). -/
theorem actualOldLocalWindowGramEq432(i:J):
    w1.gram A (e1 i)=
      (w2.gram P (e2 i)).submatrix
        (actualOldLocalWindowPatchEquiv432 w1 w2 e1 e2 geo i)
        (actualOldLocalWindowPatchEquiv432 w1 w2 e1 e2 geo i):=by
  ext x y
  simp only [Windows.gram,Matrix.of_apply,Matrix.submatrix_apply,
    actualOldLocalWindowPatchEquiv432,Equiv.subtypeEquivRight_apply]
  simp_rw [rows.linear i _ x.property,rows.linear i _ y.property]
  congr 1
  simp [geo.active i _ x.property,Subtype.ext_iff]

theorem actualOldLocalWindowSourceEq432(i:J)(q:w1.patch (e1 i)):
    w1.source A (e1 i) q=
      w2.source P (e2 i) (actualOldLocalWindowPatchEquiv432 w1 w2 e1 e2 geo i q):=by
  unfold Windows.source
  apply Finset.sum_congr rfl
  intro r _
  rw [←rows.linear i _ q.property r]
  by_cases he:w1.coeff A r q=0
  · rw [he,zero_mul,zero_mul]
  · rw [rows.offset i _ q.property r he]

/-- Exact center under the same physical-column equivalence. -/
theorem actualOldLocalWindowOriginEq432(i:J):
    actualOldLocalWindowPatchEquiv432 w1 w2 e1 e2 geo i (w1.origin (e1 i))=
      w2.origin (e2 i):=by
  apply Subtype.ext
  exact geo.loc i

theorem actualOldLocalWindowColEq432(i:J)(q:w1.patch (e1 i)):
    w1.col A (e1 i) q=
      w2.col P (e2 i) (actualOldLocalWindowPatchEquiv432 w1 w2 e1 e2 geo i q):=by
  unfold Windows.col
  rw [actualOldLocalWindowGramEq432 w1 w2 e1 e2 geo A P rows i,
    Matrix.inv_submatrix_equiv,Matrix.submatrix_apply,
    actualOldLocalWindowOriginEq432 w1 w2 e1 e2 geo i]

theorem actualOldLocalWindowEntryEq432(i:J)(q:G):
    w1.entry A (e1 i) q=w2.entry P (e2 i) q:=by
  unfold Windows.entry
  by_cases h:q∈w1.patch (e1 i)
  · have h':q∈w2.patch (e2 i):=geo.patch i ▸ h
    rw [dif_pos h,dif_pos h']
    exact actualOldLocalWindowColEq432 w1 w2 e1 e2 geo A P rows i ⟨q,h⟩
  · have h':q∉w2.patch (e2 i):=geo.patch i ▸ h
    rw [dif_neg h,dif_neg h']

theorem actualOldLocalWindowCovEq432(i j:J):
    w1.cov A (e1 i) (e1 j)=w2.cov P (e2 i) (e2 j):=by
  simp only [Windows.cov,Matrix.of_apply,
    actualOldLocalWindowEntryEq432 w1 w2 e1 e2 geo A P rows,
    geo.loc]

theorem actualOldLocalWindowMeanEq432(i:J):
    w1.mean A (e1 i)=w2.mean P (e2 i):=by
  unfold Windows.mean
  congr 1
  simp_rw [actualOldLocalWindowColEq432 w1 w2 e1 e2 geo A P rows i,
    actualOldLocalWindowSourceEq432 w1 w2 e1 e2 geo A P rows i]
  exact Equiv.sum_comp (actualOldLocalWindowPatchEquiv432 w1 w2 e1 e2 geo i) _

end
end Step17Source.Occupied.Marked
