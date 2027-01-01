import ActualOldNativeSixCarryBasePrice432
import OriginalActualPhysicalRowInputCore851

/-! Populating the original physical carry currency with the compact SU2
coarse row. Its first three real components come from the actual held
link plaquette, not assumed arbitrary `coarse` entries. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualSixPhysicalRows851 XuGap.ActualPhysicalRowsBuild851
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCurvatureChord851
  XuGap.ActualPhysicalRowPriceBinding851
open scoped Matrix BigOperators
variable {F B C K:Type} [Fintype F] [Fintype B] [Fintype C] [Fintype K]
  [DecidableEq F] [DecidableEq C]
variable {n m:ℕ} [NeZero n] [NeZero m]

theorem actualOldNativeInputCoarseFirstSq432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (hc:0≤X.cdc)(q:C):
    (∑a:Fin 3,(X.eval.coarse (q,0,a))^2)≤X.eval.cdc*(X.eval.rc q)^2 := by
  change (∑a:Fin 3,(Real.sqrt X.cdc*curvature (X.coarseGroup q) a)^2)
    ≤ X.cdc*(chord (X.coarseGroup q))^2
  simp only [mul_pow, Real.sq_sqrt hc]
  rw [←Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (curvature_chord_le _) hc

theorem actualOldNativeInputCarryBasePrice432
    (X:Input (n:=n) (m:=m) (F:=F) (B:=B) (C:=C) (K:=K))
    (hc:0≤X.cdc)(ht:0≤X.tc)(hcb:X.cdc≤2*X.bc)(q:C):
    (∑i:Fin 2, ∑a:Fin 3,(carry X.eval (q,i,a))^2)≤2*coarseBase X.eval q := by
  apply actualOldNativeSixCarryBasePrice432 X.eval hc ht hcb
  · intro p
    exact Real.sqrt_nonneg _
  · exact actualOldNativeInputCoarseFirstSq432 X hc

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeInputCarryBasePrice432
