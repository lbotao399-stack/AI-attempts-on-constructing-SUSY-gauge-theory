import XuGap.ActualCommonRNTrueWordGenerated
import XuGap.ContinuumDomain
noncomputable section
open Set
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)
 (A:ℕ→F.fields univ)
 (v:List ℕ→H) (hv:∀ l,S.resolution.Rapid (v l))
 (h0:v []=F.vacuum)
 (hs:∀ n l,((A n).val.act ⟨v l,hv l⟩:H)=v (n::l))
include h0 hs in
/-- Actual selected prefix/result identities on a countable local atom
catalogue give genuine physical words, including every finite list.
This is not an arbitrary dense roster hypothesis. -/
theorem actualRNTrueWordList_read (l:List ℕ):
    (F.word (l.map A):H)=v l:=by
  induction l with
  | nil=>exact h0.symm
  | cons n l ih=>
    change ((A n).val.act (F.word (l.map A)):H)=v (n::l)
    have he:F.word (l.map A)=⟨v l,hv l⟩:=Subtype.ext ih
    rw [he]
    exact hs n l
include h0 hs in
theorem actualRNTrueWordList_generated (l:List ℕ):
    v l∈F.generated.map S.resolution.smooth.subtype:=by
  refine ⟨F.word (l.map A),Submodule.subset_span (mem_range_self (l.map A)),?_⟩
  exact actualRNTrueWordList_read F A v hv h0 hs l
#print axioms XuGap.actualRNTrueWordList_read
#print axioms XuGap.actualRNTrueWordList_generated
end XuGap
