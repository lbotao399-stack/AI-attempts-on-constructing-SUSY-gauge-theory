import ActualOldNativeRatioOccurrenceCore432
/-! Same actual selected window mean equals the literal original full
ratio mean on each selected coordinate, using actual window column
and full selected source. No re-fit of the affine mean. -/
namespace Step17Source.Occupied.Marked
open Matrix XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851
 XuGap.ActualPhysicalWindowResidual851 XuGap.ActualSelectedWindowMean851
open scoped Matrix BigOperators
noncomputable section
variable {I G R:Type}[Fintype G][DecidableEq G][Fintype R]
theorem actualOldNativeSelectedWindowMeanBinding432(w:Windows I G)(A:Rows G R)(O:NativeWindowRoster G)
    (hO:∀i:I,O.patch (w.loc i)=w.patch i)(i:I):
    w.mean A i=actualFullMean (fullSelectedGram w A) O (fullSelectedSource w A) (w.loc i):=by
  rw [actualOldNativeRatioMeanExact432]
  unfold Windows.mean
  congr 1
  calc
    (∑x:w.patch i,w.col A i x*w.source A i x)=
        ∑x:w.patch i,actualRtilde (fullSelectedGram w A) O 0 x.val (w.loc i)*fullSelectedSource w A x.val:=by
      apply Finset.sum_congr rfl
      intro x _
      rw [←actualSelectedRtildeEntry w A O hO]
      simp [Windows.entry,x.property,Windows.source,fullSelectedSource]
    _=∑x∈w.patch i,actualRtilde (fullSelectedGram w A) O 0 x (w.loc i)*fullSelectedSource w A x:=
      (Finset.sum_subtype (w.patch i) (by intro x;rfl) (fun x:G=>actualRtilde (fullSelectedGram w A) O 0 x (w.loc i)*fullSelectedSource w A x)).symm
    _=∑x:G,actualRtilde (fullSelectedGram w A) O 0 x (w.loc i)*fullSelectedSource w A x:=by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro x _ hx
      rw [←actualSelectedRtildeEntry w A O hO]
      simp [Windows.entry,hx]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedWindowMeanBinding432
