import ActualOldNativeSelectedAffineEnergy432
import ActualOldNativeMandatoryRawActionCore432
/-! Exact selected affine subtraction in the original mandatory raw
source, including all H and all row slots. Every unselected original
row has literal zero f and L, so the guarded energy equals full
selected matrix square. No new selected row fit. -/
namespace Step17Source.Occupied.Marked
open XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 Matrix
open XuGap.ActualOldReverseRawTaggedPredictor432
open scoped Matrix BigOperators
noncomputable section
variable {I G H R:Type}[Fintype G][DecidableEq G][Fintype H][Fintype R]
theorem actualOldNativeMandatoryAffineEnergyBind432(w:Windows I G)(A:Rows G (H×R))
    (selected:H→R→Bool)(a:G→ℝ)(ha:∀x:G,x∉w.active→a x=0)
    (hzero:∀h r,selected h r=false→A.f (h,r)=0 ∧ ∀q,A.L (h,r) q=0):
    actualOldNativeMandatoryAffineAction432 selected (fun h r=>A.f (h,r)+∑q:G,A.L (h,r) q*a q)=
      actualOldNativeSelectedAffineEnergy432 w A a:=by
  unfold actualOldNativeMandatoryAffineAction432 actualOldNativeSelectedAffineEnergy432
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_div,actualOldNativeSelectedAffineVectorUnmasked432 w A a ha]
  apply Finset.sum_congr rfl
  intro h _
  apply Finset.sum_congr rfl
  intro r _
  cases hs:selected h r
  · obtain ⟨hf,hL⟩:=hzero h r hs
    simp [hs,hf,hL]
  · simp [hs]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMandatoryAffineEnergyBind432
