import Mathlib

/-! Actual axial tree and fine positive links fix the scalar count.
Each coarse site has L^4 fine sites, four positive links per site,
and a tree of L^4-1 edges. Three color coordinates per surviving
link, including inactive identity precision completion. -/
namespace XuGap.ActualU03ScalarLinkCounts948
open Finset
variable {I:Type*} [DecidableEq I]

theorem nonTree_count (links tree:Finset I) (L V:ℕ) (hL:0<L)
    (ht:tree⊆links) (hlinks:links.card=4*L^4*V)
    (htree:tree.card=(L^4-1)*V) :
    (links\tree).card=(3*L^4+1)*V := by
  have h : 0<L^4:=pow_pos hL _
  rw [card_sdiff ht,hlinks,htree]
  have e : 4*L^4=(L^4-1)+(3*L^4+1) := by omega
  rw [e,Nat.add_mul,Nat.add_sub_cancel_left]

theorem color_precision_count (V T L:ℕ) (hT:T=(3*L^4+1)*V) :
    Fintype.card (Fin 3 × Fin T)=3*(3*L^4+1)*V := by
  simp [hT,Nat.mul_assoc]

end XuGap.ActualU03ScalarLinkCounts948

#print axioms XuGap.ActualU03ScalarLinkCounts948.nonTree_count
#print axioms XuGap.ActualU03ScalarLinkCounts948.color_precision_count
