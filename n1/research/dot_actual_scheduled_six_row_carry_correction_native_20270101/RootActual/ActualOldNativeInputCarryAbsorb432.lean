import ActualOldNativeInputCarryBasePrice432
import ActualOldNativeSixCarryAbsorb432

/-! The same original compact physical input, with the coarse carry
paid by its actual scalar base.  The localized two-strike row estimates
are the remaining receipts. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]
variable {n m:ℕ} [NeZero n] [NeZero m]

theorem actualOldNativeInputCarryCorrectionAbsorb432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (hc:0≤X.cdc)(ht:0≤X.tc)(hcb:X.cdc≤2*X.bc)
    (g η:C→ℝ)(r:CC C→ℝ)(hg0:∀q,0≤g q)(hη:∀q,0<η q)
    (hg:∀q:CC C,(∑j:CC C,|defectMatrix X.eval q j|)≤g q.1)
    (hr:∀q:CC C,|(X.Mᵀ*ᵥeAll X.eval) q-X.eval.coarse q|≤r q):
    |(∑q:C,mismatchEnergy X.eval q)+(∑q:C,defectEnergy X.eval q)|
       ≤(∑q:C,(g q+η q)*coarseBase X.eval q)
        +(∑i:CC C,r i^2/η i.1)/2 := by
  exact actualOldNativeSixCarryCorrectionAbsorb432 X.eval
    (actualOldNativeInputCarryBasePrice432 X hc ht hcb) g η r hg0 hη hg hr

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputCarryCorrectionAbsorb432
