import XuGap.OriginalShortRootedPacking851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {L X:Type*}[Fintype L][DecidableEq X]
/-- The countable physical generator restricts to arbitrary finite
labels and finite labelled-tree depth. This uniform hit envelope is
what passes to the actual countable packing source, with no factor
of period volume. -/
theorem originalShortRootedPackingHit851
    (w:L→ℝ)(hw:∀ l,0≤w l)(support:L→Finset X)(n:L→ℝ)
    (hn:∀ l,0≤n l)(b a B:ℝ)(ha:0≤a)(hB:0≤B)
    (hCover:∀ l,(support l).card≤b*n l)(hSmall:b*B≤a)
    (hHit:∀ x,(∑ l:L,if x∈support l then w l*Real.exp (a*n l) else 0)≤B)
    (h:ℕ)(x:X):
    (∑ l:L,if x∈support l then originalShortRootTreeMajorant851 w support h l else 0)≤B:=by
  apply le_trans _ (hHit x)
  apply Finset.sum_le_sum
  intro l _
  split_ifs
  · exact originalShortRootTreeBound851 w hw support n hn b a B ha hB hCover hSmall hHit h l
  · rfl
#print axioms originalShortRootedPackingHit851
end
end XuGap.NativeSchwartz
