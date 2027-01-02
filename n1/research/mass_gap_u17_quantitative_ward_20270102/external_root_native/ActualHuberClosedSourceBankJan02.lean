import ActualCorrectedRegionalClosedScalarJan02
import ActualOldCumulativeGraphScalarHeldFamily432

/-! A genuine zero-letter closed scalar source key per actual
physical external face, hosted at its actual parent slot. This
is source-only until the corrected terminal dispatcher and
native imports replay. No old graph-edge anchor is fabricated. -/
noncomputable section
namespace Step17Source.Occupied.ActualHuberClosedSourceBankJan02
open Step17Source.Occupied.Marked Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432 OriginalActualCompletePathMatrix948
open scoped BigOperators Matrix
variable {M:ℕ+} {Src Read:Type} [Fintype Src] [DecidableEq Src]
local notation "PS" => Slot M
variable (anchor:Src→PS) (q:Src→ℂ) (price:Src→ℝ)
  (hprice:∀f,0≤price f)

/-- The actual source face occurrence f has one path on its
canonical physical parent slot, not one path per fiber slot. -/
def sourceBank:PathMatrix PS PS where
  Path i j:={f:Src // anchor f=i ∧ i=j}
  finite i j:=by classical infer_instance
  coef i j f:=q f.val
  weight i j f:=price f.val
  weight_nonneg i j f:=hprice f.val

def sourceReads (reads:Src→List Read) (i j:PS)
    (f:(sourceBank anchor q price hprice).Path i j):List Read :=
  reads f.val

/-- One source key per actual face occurrence even when several
different faces share one parent slot. -/
def sourceDiagonalEquiv: (Σi:PS,(sourceBank anchor q price hprice).Path i i)≃Src where
  toFun k:=k.2.val
  invFun f:=⟨anchor f,⟨f,rfl,rfl⟩⟩
  left_inv k:=by
    rcases k with ⟨i,⟨f,h⟩⟩
    have hi:anchor f=i:=h.1
    subst i
    rfl
  right_inv f:=rfl

theorem sourceTrace_exact [Fintype PS]:
    Matrix.trace (signed (sourceBank anchor q price hprice))=∑f:Src,q f:=by
  classical
  letI (i:PS):Fintype ((sourceBank anchor q price hprice).Path i i):=
    (sourceBank anchor q price hprice).finite i i
  unfold Matrix.trace signed
  rw [←Fintype.sum_sigma]
  exact Fintype.sum_equiv (sourceDiagonalEquiv anchor q price hprice) _ _ (fun _=>rfl)


/-- Actual live held-family shape is independent of the active
coordinates. Coefficient is the literal physical score in the
same old completed chart; price uses the true fixed read rate. -/
def sourceHeldFamily {Chart:Type}(z0:Chart)(qLive:Chart→Src→ℂ) :
    ActualHeldPathFamily Chart PS PS where
  shape:=sourceBank anchor (qLive z0) price hprice
  coeff z i j f:=qLive z f.val

theorem sourceBankWeightGEOne (hOne:∀f,1≤price f)
    (i j:PS)(f:(sourceBank anchor q price hprice).Path i j):
    1≤(sourceBank anchor q price hprice).weight i j f :=
  hOne f.val


end Step17Source.Occupied.ActualHuberClosedSourceBankJan02
#print axioms Step17Source.Occupied.ActualHuberClosedSourceBankJan02.sourceTrace_exact
