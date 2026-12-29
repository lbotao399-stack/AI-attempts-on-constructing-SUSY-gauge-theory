import XuGap.OriginalMarkedJoinedActualReindex944

/-! Original Lemma 11.1 local completion: outside selected guards
and marked component supports, globally active coordinates and
row values may change. For fixed literal local windows, equality
of every ACTIVE projected crossing row, offsets contributing
there, and active/inactive decisions there gives exactly the same
actual Gaussian parameters. No exterior equality or normalized
conditional likelihood assumption. -/
noncomputable section
namespace XuGap.MagneticGrid
open Matrix Finset
open XuGap.Sprint19
variable {I G R:Type} [DecidableEq G]

def originalJoinedOtherActive944 (w:Windows I G) (active:Finset G)
    (hl:∀ i,w.loc i∈active):Windows I G where
  loc:=w.loc
  active:=active
  patch:=w.patch
  center:=w.center
  live:=hl

structure OriginalJoinedLocalAgree944 (w:Windows I G) (active:Finset G)
    (hl:∀ i,w.loc i∈active) (A P:Rows G R):Prop where
  active_eq:∀ i (x:w.patch i),x.val∈w.active ↔ x.val∈active
  row_eq:∀ i r (x:w.patch i),w.coeff A r x =
    (originalJoinedOtherActive944 w active hl).coeff P r x
  offset_eq:∀ i r (x:w.patch i),w.coeff A r x≠0→A.f r=P.f r

variable [Fintype R]

theorem originalJoinedLocalGram944 (w:Windows I G) (active:Finset G)
    (hl:∀ i,w.loc i∈active) (A P:Rows G R)
    (h:OriginalJoinedLocalAgree944 w active hl A P) (i:I):
    w.gram A i=(originalJoinedOtherActive944 w active hl).gram P i:=by
  ext x y
  simp only [Windows.gram,Matrix.of_apply]
  rw [show (originalJoinedOtherActive944 w active hl).active=active from rfl]
  simp_rw [h.row_eq i]
  simp [h.active_eq i x]

theorem originalJoinedLocalSource944 (w:Windows I G) (active:Finset G)
    (hl:∀ i,w.loc i∈active) (A P:Rows G R)
    (h:OriginalJoinedLocalAgree944 w active hl A P) (i:I):
    w.source A i=(originalJoinedOtherActive944 w active hl).source P i:=by
  funext x
  apply Finset.sum_congr rfl
  intro r _
  rw [←h.row_eq i r x]
  by_cases hz:w.coeff A r x=0
  · rw [hz,zero_mul,zero_mul]
  · rw [h.offset_eq i r x hz]

theorem originalJoinedLocalColumn944 (w:Windows I G) (active:Finset G)
    (hl:∀ i,w.loc i∈active) (A P:Rows G R)
    (h:OriginalJoinedLocalAgree944 w active hl A P) (i:I):
    w.col A i=(originalJoinedOtherActive944 w active hl).col P i:=by
  funext x
  unfold Windows.col
  rw [originalJoinedLocalGram944 w active hl A P h i]
  rfl

theorem originalJoinedLocalParams944 (w:Windows I G) (active:Finset G)
    (hl:∀ i,w.loc i∈active) (A P:Rows G R)
    (h:OriginalJoinedLocalAgree944 w active hl A P):
    w.cov A=(originalJoinedOtherActive944 w active hl).cov P ∧
      w.mean A=(originalJoinedOtherActive944 w active hl).mean P:=by
  constructor
  · ext i j
    change (w.entry A i (w.loc j)+w.entry A j (w.loc i))/2=_
    change _=((originalJoinedOtherActive944 w active hl).entry P i (w.loc j)+
      (originalJoinedOtherActive944 w active hl).entry P j (w.loc i))/2
    simp only [Windows.entry,originalJoinedLocalColumn944 w active hl A P h]
    rfl
  · funext i
    unfold Windows.mean
    rw [originalJoinedLocalColumn944 w active hl A P h i,
      originalJoinedLocalSource944 w active hl A P h i]
    rfl

#print axioms originalJoinedLocalGram944
#print axioms originalJoinedLocalSource944
#print axioms originalJoinedLocalColumn944
#print axioms originalJoinedLocalParams944
end XuGap.MagneticGrid
