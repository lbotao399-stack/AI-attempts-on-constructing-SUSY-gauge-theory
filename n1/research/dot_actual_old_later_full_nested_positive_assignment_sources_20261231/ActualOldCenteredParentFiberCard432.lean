import OriginalActualCenteredCellLabelCount851

/-! Exact original ordinary centered parent fiber on the
native projected anchor roster. Reuse the already compiled
actual native centered-digit injection (parent+remainder),
not a new tree source or arbitrary cardinality cap. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualCenteredCellLabelCount851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

def actualOldCenteredParentFiberEmbedding432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:NativeSite m):
    {x:Site n // nativeCenteredParent (m:=m) L x=y}↪(Fin 4→Fin L) where
  toFun x:=nativeChildOffset L hL x.1
  inj' := by
    intro x x' h
    apply Subtype.ext
    apply nativeCenteredDigitInjective L hL hn
    exact Prod.ext (x.property.trans x'.property.symm) h

theorem actualOldCenteredParentFiberCard432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(y:NativeSite m):
    Fintype.card {x:Site n // nativeCenteredParent (m:=m) L x=y}≤L^4:=by
  classical
  have h:=Fintype.card_le_of_injective
    (actualOldCenteredParentFiberEmbedding432 L hL hn y)
    (actualOldCenteredParentFiberEmbedding432 L hL hn y).injective
  simpa [Fintype.card_pi] using h

end
end Step17Source.Occupied.Marked
