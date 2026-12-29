import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic

/-! Complete actual finite recursive query support. The stage map is the
original deterministic physical computation on the held input (including
all held random variables as immutable wires). A local stage dependency
statement must already include all guard, repair, predictor, candidate
weights and conditional normalizer reads. The closure retains them through
every predecessor stage, including unused branches; no independence,
reconstructed path, or current occurrence theorem is supplied here. -/
noncomputable section
namespace XuGap.ActualStationaryRecursiveQueries948
open scoped BigOperators
variable {K V:Type*} [DecidableEq K]

abbrev QueryStages := ℕ→K→Finset K
abbrev StageMaps := ℕ→(K→V)→K→V

def LocalRead (R:QueryStages (K:=K)) (F:StageMaps (K:=K) (V:=V)):Prop:=
  ∀ j x y k,(∀ q∈R j k,x q=y q)→F j x k=F j y k

def completeQueries (R:QueryStages (K:=K)):ℕ→K→Finset K
  | 0,k=>{k}
  | j+1,k=>(R j k).biUnion (completeQueries R j)

def originalHistory (F:StageMaps (K:=K) (V:=V)) (x:K→V):ℕ→K→V
  | 0=>x
  | j+1=>F j (originalHistory F x j)

theorem originalHistory_same (R:QueryStages (K:=K)) (F:StageMaps (K:=K) (V:=V))
    (hF:LocalRead R F) (x y:K→V) (j:ℕ) (k:K)
    (h:∀ q∈completeQueries R j k,x q=y q):
    originalHistory F x j k=originalHistory F y j k:=by
  induction j generalizing k with
  | zero=>exact h k (Finset.mem_singleton_self _)
  | succ j ih=>
    apply hF j (originalHistory F x j) (originalHistory F y j) k
    intro q hq
    apply ih q
    intro r hr
    exact h r (Finset.mem_biUnion.mpr ⟨q,hq,hr⟩)

theorem completeQueries_card (R:QueryStages (K:=K)) (C:ℕ→ℕ)
    (hC:∀ j k,(R j k).card≤C j) (j:ℕ) (k:K):
    (completeQueries R j k).card≤∏ i∈Finset.range j,C i:=by
  induction j generalizing k with
  | zero=>simp [completeQueries]
  | succ j ih=>
    change ((R j k).biUnion (completeQueries R j)).card≤_
    rw [Finset.prod_range_succ]
    exact (Finset.card_biUnion_le_card_mul _ _ _ (fun q _=>ih q)).trans
      (by rw [mul_comm]; exact Nat.mul_le_mul_left _ (hC j k))

theorem completeQueries_radius (R:QueryStages (K:=K))
    (dist:K→K→ℝ) (radius:ℕ→ℝ) (hzero:∀ k,dist k k=0)
    (htri:∀ k q r,dist k r≤dist k q+dist q r)
    (hR:∀ j k q,q∈R j k→dist k q≤radius j) (j:ℕ) (k q:K)
    (hq:q∈completeQueries R j k):
    dist k q≤∑ i∈Finset.range j,radius i:=by
  induction j generalizing k with
  | zero=>
    have he:q=k:=Finset.mem_singleton.mp hq
    subst q
    simp [hzero]
  | succ j ih=>
    obtain ⟨r,hr,hqr⟩:=Finset.mem_biUnion.mp hq
    rw [Finset.sum_range_succ]
    exact (htri k r q).trans (by
      rw [add_comm]
      exact add_le_add (ih r hqr) (hR j k r hr))

end XuGap.ActualStationaryRecursiveQueries948
end
#print axioms XuGap.ActualStationaryRecursiveQueries948.originalHistory_same
#print axioms XuGap.ActualStationaryRecursiveQueries948.completeQueries_card
#print axioms XuGap.ActualStationaryRecursiveQueries948.completeQueries_radius

