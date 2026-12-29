import XuGap.OriginalShortMandatoryHalo851
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators
variable {X K M:Type}[Fintype X][DecidableEq X][CommMonoidWithZero M]
/-- Original (11.1) uses the complement of the selected original K
supports, not the enlarged component supports. Suppression retains
the very same site as a query in the generator. -/
def originalShortRawCoverage851 (selected:Finset K)(support:K→Finset X)
    (flags:Finset X)(assigned:K→Finset X):Prop:=
  flags⊆selected.biUnion support ∧
  ∀ k∈selected,assigned k=flags∩support k
local instance (selected:Finset K)(support:K→Finset X)(flags:Finset X)(assigned:K→Finset X):
    Decidable (originalShortRawCoverage851 selected support flags assigned):=Classical.propDecidable _
def originalShortQFactor851 (selected:Finset K)(support:K→Finset X)
    (flags:Finset X)(x:X):M:=
  if x∈selected.biUnion support then 1 else if x∈flags then 0 else 1
def originalShortKFlagFactor851 (support:K→Finset X)(flags:Finset X)
    (assigned:K→Finset X)(k:K):M:=if assigned k=flags∩support k then 1 else 0
/-- Actual selected K list and its unselected-site no-flag product
are precisely original coverage, with negative tests retained. -/
theorem originalShortRawCoverageProduct851
    (selected:Finset K)(support:K→Finset X)(flags:Finset X)(assigned:K→Finset X):
    (∏ k∈selected,originalShortKFlagFactor851 (M:=M) support flags assigned k)*
      (∏ x:X,originalShortQFactor851 (M:=M) selected support flags x)=
      (if originalShortRawCoverage851 selected support flags assigned then 1 else 0):=by
  classical
  by_cases h:originalShortRawCoverage851 selected support flags assigned
  · rw [if_pos h]
    have hk:(∏ k∈selected,originalShortKFlagFactor851 (M:=M) support flags assigned k)=1:=by
      apply Finset.prod_eq_one
      intro k hk
      simp [originalShortKFlagFactor851,h.2 k hk]
    have hq:(∏ x:X,originalShortQFactor851 (M:=M) selected support flags x)=1:=by
      apply Finset.prod_eq_one
      intro x _
      by_cases hx:x∈selected.biUnion support
      · simp [originalShortQFactor851,hx]
      · have hx':x∉flags:=fun hb=>hx (h.1 hb)
        simp [originalShortQFactor851,hx,hx']
    rw [hk,hq,one_mul]
  · rw [if_neg h]
    by_cases hb:flags⊆selected.biUnion support
    · have hk:¬∀ k∈selected,assigned k=flags∩support k:=fun hk=>h ⟨hb,hk⟩
      push_neg at hk
      obtain ⟨k,hks,hke⟩:=hk
      have hz:originalShortKFlagFactor851 (M:=M) support flags assigned k=0:=by
        simp [originalShortKFlagFactor851,hke]
      rw [Finset.prod_eq_zero hks hz,zero_mul]
    · have hx:∃ x,x∈flags ∧ x∉selected.biUnion support:=by
        simpa only [Finset.not_subset] using hb
      obtain ⟨x,hxf,hxs⟩:=hx
      have hz:originalShortQFactor851 (M:=M) selected support flags x=0:=by
        simp [originalShortQFactor851,hxs,hxf]
      rw [Finset.prod_eq_zero (Finset.mem_univ x) hz,mul_zero]
/- On actual disjoint original supports each flagged site has a
unique selected K owner, with the exact assigned set. No independent
owner for the same physical flag on enlarged supports. -/
omit [Fintype X] in
theorem originalShortRawFlagOwner851
    (selected:Finset K)(support:K→Finset X)(flags:Finset X)(assigned:K→Finset X)
    (hDis:∀ k∈selected,∀ l∈selected,k≠l→Disjoint (support k) (support l))
    (h:originalShortRawCoverage851 selected support flags assigned)(x:X)(hx:x∈flags):
    ∃! k,k∈selected ∧ x∈assigned k:=by
  obtain ⟨k,hks,hkx⟩:=Finset.mem_biUnion.mp (h.1 hx)
  refine ⟨k,⟨hks,by rw [h.2 k hks];exact Finset.mem_inter.mpr ⟨hx,hkx⟩⟩,?_⟩
  intro l hl
  by_contra hn
  have hxl:x∈support l:=(Finset.mem_inter.mp (show x∈flags∩support l by simpa only [h.2 l hl.1] using hl.2)).2
  exact (Finset.disjoint_left.mp (hDis l hl.1 k hks hn)) hxl hkx
#print axioms originalShortRawCoverageProduct851
#print axioms originalShortRawFlagOwner851
end
end XuGap.NativeSchwartz
