import ActualOldRatioProvenanceRosterNodup432
import ActualOldRatioUnitExternalRoster432

/-! Exact finite actual provenance sum under one inserted current
ratio unit. The literal original list is not deduplicated
numerically. All outside-image terms are zero by the actual
unit criterion (or another genuine zero), and canonical branch
values include the SAME original physical mask/guard/observer
receipt. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Basis"=>Finset (SignedSlot (Slot N.val))
local notation "Roster"=>actualOldInheritedProvenanceRoster432 (N:=N)
variable (n k:ℕ)(A:Basis)(hk:k≤n)
local notation "ins"=>actualOldRatioInsertUnitBasis432 k A
local notation "Short"=>(Roster n).toFinset
local notation "Long"=>(Roster (n+1)).toFinset
variable (f g:List(Basis×Basis)→ℂ)
variable (hCanon:∀b∈Roster n,g(ins b)=f b)
variable (hOutside:∀b∈Roster (n+1),b≠ins (b.eraseIdx k)→g b=0)

/-- This is the actual list sum used in DirectRead; no factor
counting or regrouping across genuinely distinct path labels. -/
theorem actualOldRatioCanonicalProvenanceSum432:
    ((Roster (n+1)).map g).sum=((Roster n).map f).sum:=by
  classical
  have hs:Short.toList.Perm (Roster n):=by
    apply List.perm_ext_iff_of_nodup Finset.nodup_toList (actualOldRatioProvenanceRosterNodup432 n)
    simp
  have hl:Long.toList.Perm (Roster (n+1)):=by
    apply List.perm_ext_iff_of_nodup Finset.nodup_toList (actualOldRatioProvenanceRosterNodup432 (n+1))
    simp
  -- Replace equal unordered enumeration by the original exact sum.
  have hS:((Roster n).map f).sum=∑b∈Short,f b:=by
    rw [←Finset.sum_toList]
    exact (hs.map f).sum_eq.symm
  have hL:((Roster (n+1)).map g).sum=∑b∈Long,g b:=by
    rw [←Finset.sum_toList]
    exact (hl.map g).sum_eq.symm
  rw [hL,hS]
  let Q:=Short.image ins
  have hsub:Q⊆Long:=by
    intro b hb
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp hb
    exact List.mem_toFinset.mpr (actualOldRatioUnitBasisInsertRoster432 n k A hk v
      (List.mem_toFinset.mp hv))
  calc
    (∑b∈Long,g b)=∑b∈Q,g b:=by
      symm
      apply Finset.sum_subset hsub
      intro b hb hb'
      have hlen:b.length=n+1:=(actualOldRatioProvenanceRosterMem432 (n+1) b).mp
        (List.mem_toFinset.mp hb)
      have he:(b.eraseIdx k).length=n:=by simp [List.length_eraseIdx,hlen];omega
      apply hOutside b (List.mem_toFinset.mp hb)
      intro heq
      exact hb' (Finset.mem_image.mpr ⟨b.eraseIdx k,List.mem_toFinset.mpr
        ((actualOldRatioProvenanceRosterMem432 n _).mpr he),heq.symm⟩)
    _=_:=by
      unfold Q
      rw [Finset.sum_image]
      · apply Finset.sum_congr rfl
        intro b hb
        exact hCanon b (List.mem_toFinset.mp hb)
      · intro x hx y hy hxy
        have hx':x.length=n:=(actualOldRatioProvenanceRosterMem432 n x).mp (List.mem_toFinset.mp hx)
        have hy':y.length=n:=(actualOldRatioProvenanceRosterMem432 n y).mp (List.mem_toFinset.mp hy)
        have he:=congrArg (fun l:List(Basis×Basis)=>l.eraseIdx k) hxy
        simpa only [actualOldRatioUnitBasisEraseInserted432 k A x (hx'.symm ▸ hk),
          actualOldRatioUnitBasisEraseInserted432 k A y (hy'.symm ▸ hk)] using he

end
end Step17Source.Occupied.Marked
