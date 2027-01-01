import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
import Mathlib.Tactic

/-! Faa di Bruno partitions with one part: exact all-input block.
Every other partition of a positive order has at least two nonempty
parts and hence all part orders are strictly smaller. This is the
finite combinatorics used to isolate the actual implicit highest jet. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open OrderedFinpartition
open scoped BigOperators
open Set

def rawTopNativeImplicitOnePart432(n:ℕ)(hn:0<n):OrderedFinpartition n where
  length:=1
  partSize:=fun _=>n
  partSize_pos:=fun _=>hn
  emb:=fun _ j=>j
  emb_strictMono:=fun _=>strictMono_id
  parts_strictMono:=by intro i j hij;have h:i=j:=Subsingleton.elim _ _;subst j;exact (lt_irrefl _ hij).elim
  disjoint:=by intro i _ j _ hij;exact (hij (Subsingleton.elim _ _)).elim
  cover:=fun j=>⟨0,⟨j,rfl⟩⟩

theorem rawTopNativeImplicitOnePartUnique432(n:ℕ)(hn:0<n)(c:OrderedFinpartition n)(hc:c.length=1):
    c=rawTopNativeImplicitOnePart432 n hn:=by
  have hsum:(∑j:Fin c.length,c.partSize j)=n:=by
    simpa [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr c.equivSigma
  rcases c with ⟨l,s,hs,b,hb,hm,hd,hcover⟩
  dsimp at hc hsum
  subst l
  have hs':s=(fun _=>n):=by
    funext i
    have hi:i=0:=Subsingleton.elim _ _
    subst i
    simpa [Fin.sum_univ_one] using hsum
  subst s
  have hb':b=(fun (_:Fin 1) (j:Fin n)=>j):=by
    funext i j
    have h:=hb i
    exact le_antisymm (h.le_id j) (h.id_le j)
  subst b
  rfl

theorem rawTopNativeImplicitOtherPartSmaller432(n:ℕ)(hn:0<n)(c:OrderedFinpartition n)
    (hc:1<c.length)(i:Fin c.length):c.partSize i<n:=by
  have hsum:(∑j:Fin c.length,c.partSize j)=n:=by
    simpa [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr c.equivSigma
  have hj:∃j:Fin c.length,j≠i:=by
    have h:Nontrivial (Fin c.length):=Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hc)
    exact exists_ne i
  obtain ⟨j,hji⟩:=hj
  have hle:c.partSize i+c.partSize j≤∑k:Fin c.length,c.partSize k:=by
    let T:Finset (Fin c.length):={i,j}
    have hT:∑k∈T,c.partSize k=c.partSize i+c.partSize j:=by simp [T,Ne.symm hji]
    rw [←hT]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T) (fun _ _ _=>Nat.zero_le _)
  have hpos:=c.partSize_pos j
  omega

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeImplicitOtherPartSmaller432

#print axioms Step17Source.Occupied.Marked.rawTopNativeImplicitOnePartUnique432
