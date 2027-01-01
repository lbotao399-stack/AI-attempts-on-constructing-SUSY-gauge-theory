import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Int.Even
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

/-! Exact combinatorics underlying reflected finite partial matchings.
Removing two matched equal-parity legs is an even block: swapping the
order of two pair removals has no effect on Koszul sign. The only
remaining sign for a cross matching is the ordinary fermion inversion
sign in positive (unreversed) open-leg order. -/
namespace FreeMatchingSignsLite
open scoped BigOperators

def between (a b x:ℕ):ℤ:=if a<x ∧ x<b then 1 else 0

/-- Intervals meet in one endpoint precisely when the pairs cross.
Disjoint and nested intervals contribute even parity. Both pair
orientation choices are increasing in the original live word. -/
theorem pair_removal_parity (a b c d:ℕ) (hab:a<b) (hcd:c<d)
    (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d):
    ∃ k:ℤ,between a b c+between a b d-
      between c d a-between c d b = 2*k:=by
  unfold between
  split <;> split <;> split <;> split <;>
    (first | exact ⟨0,by omega⟩ | exact ⟨1,by omega⟩ |
      exact ⟨-1,by omega⟩ | omega)

/-- One odd remove crosses the surviving opposite pair's two endpoints
only when both pairs are odd. Hence the full two-removal sign is
order-independent in all four parity choices. -/
theorem pair_removal_sign (a b c d:ℕ) (hab:a<b) (hcd:c<d)
    (hac:a≠c) (had:a≠d) (hbc:b≠c) (hbd:b≠d)
    (o p:Bool):
    Even ((if o && p then 1 else 0:ℤ) *
      (between a b c+between a b d-between c d a-between c d b)):=by
  obtain ⟨k,hk⟩:=pair_removal_parity a b c d hab hcd hac had hbc hbd
  rw [hk]
  cases o <;> cases p
  · exact ⟨0,by simp⟩
  · exact ⟨0,by simp⟩
  · exact ⟨0,by simp⟩
  · exact ⟨k,by change 1*(2*k)=k+k; ring⟩

/-- Rank among still-unpaired right odd legs; use only indices strictly
before the current left odd leg in its positive ordering. -/
def earlier {n:ℕ}(j:Fin n):Finset (Fin n):=
  Finset.univ.filter fun i => i<j
def smaller {n:ℕ}(π:Equiv.Perm (Fin n)) (j:Fin n):Finset (Fin n):=
  (earlier j).filter fun i =>π i<π j
def larger {n:ℕ}(π:Equiv.Perm (Fin n)) (j:Fin n):Finset (Fin n):=
  (earlier j).filter fun i =>π j<π i

theorem earlier_partition {n:ℕ}(π:Equiv.Perm (Fin n)) (j:Fin n):
    (smaller π j).card+(larger π j).card=(earlier j).card:=by
  have eq:smaller π j∪larger π j=earlier j:=by
    ext i
    simp only[Finset.mem_union,smaller,larger,earlier,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · tauto
    · intro h
      have ne:π i≠π j:=fun e=>h.ne (π.injective e)
      rcases lt_or_gt_of_ne ne with e|e
      · exact Or.inl ⟨h,e⟩
      · exact Or.inr ⟨h,e⟩
  have d:Disjoint (smaller π j) (larger π j):=by
    rw[Finset.disjoint_left]
    intro i hi hj
    exact lt_irrefl _ ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2)
  rw[←Finset.card_union_of_disjoint d,eq]

/-- Cross matching in reflected (reverse-left, forward-right) order:
at step j the crossing count is (# earlier left odd legs) plus
(# earlier left odd legs whose ket mate is before its mate). It
differs from the inversion count of that row by an even integer. -/
theorem cross_row_parity {n:ℕ}(π:Equiv.Perm (Fin n)) (j:Fin n):
    (earlier j).card+(smaller π j).card=
      (larger π j).card+2*(smaller π j).card:=by
  have h:=earlier_partition π j
  omega

theorem cross_total_parity {n:ℕ}(π:Equiv.Perm (Fin n)):
    (∑ j:Fin n,((earlier j).card+(smaller π j).card)) =
      (∑ j:Fin n,(larger π j).card)+2*(∑ j:Fin n,(smaller π j).card):=by
  simp_rw[cross_row_parity]
  rw[Finset.sum_add_distrib,Finset.mul_sum]

#print axioms FreeMatchingSignsLite.pair_removal_parity
#print axioms FreeMatchingSignsLite.pair_removal_sign
#print axioms FreeMatchingSignsLite.cross_row_parity
#print axioms FreeMatchingSignsLite.cross_total_parity
end FreeMatchingSignsLite
