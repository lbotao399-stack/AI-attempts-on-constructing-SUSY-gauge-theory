import B7ActualOldNativeTargetCoverCurrency432
import ActualOldRatioRootPriceExactOriginal432

/-! Literal target coverNumber on actual ordered full ratio
factor read union. Uses exact upstream Corona.meets_sum
at shared genuine endpoint. Nonzero positive factor path
only for metric estimate, no deletion of fixed structural labels.
Source-only. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators Matrix
open Matrix XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {M:ℕ+}{G:Type}[Fintype G][DecidableEq G]
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "YS"=>YM.Lattice.Site M
local notation "cN"=>YM.Lattice.coverNumber
variable (E A:Matrix G G ℝ)(readE readG:G→G→Finset YS)(anchor:G→YS)
variable (b kE kG:ℕ)(hb:0<b)
variable (hEndE:∀q k,anchor q∈readE q k∧anchor k∈readE q k)
variable (hEndG:∀q k,anchor q∈readG q k∧anchor k∈readG q k)
variable (hRE:∀q k,E q k≠0→∀x∈readE q k,
  nativeSupDist (anchor q) x≤kE*b)
variable (hRG:∀q k,A q k≠0→∀x∈readG q k,
  nativeSupDist (anchor q) x≤kG*b)

theorem actualOldRatioOrderedTargetUnionEndpoint432(i j:G)(l:List G):
    anchor i∈actualOldRatioOrderedFactorReadUnion432 readE readG i j l ∧
    anchor j∈actualOldRatioOrderedFactorReadUnion432 readE readG i j l:=by
  induction l generalizing i with
  | nil=>exact hEndG i j
  | cons k l ih=>
    exact ⟨Finset.mem_union_left _ (hEndE i k).1,Finset.mem_union_right _ (ih k).2⟩

theorem actualOldRatioOrderedTargetCoverBound432(i j:G)(l:List G)
    (hn:actualOldHalfPathFactor432 E A i j l≠0):
    cN b (actualOldRatioOrderedFactorReadUnion432 readE readG i j l)≤
      l.length*(kE+kE+1)^4+(kG+kG+1)^4:=by
  induction l generalizing i with
  | nil=>
    exact (actualOldTargetHaloWitness432 b (kG*b) hb kG le_rfl
      (readG i j) (anchor i) (hRG i j hn)).trans (by simp)
  | cons k l ih=>
    have h0:E i k≠0:=fun hz=>hn (by simp [actualOldHalfPathFactor432,hz])
    have h1:actualOldHalfPathFactor432 E A k j l≠0:=fun hz=>hn (by simp [actualOldHalfPathFactor432,hz])
    have h2:=actualOldTargetHaloWitness432 b (kE*b) hb kE le_rfl
      (readE i k) (anchor i) (hRE i k h0)
    have h3:=ih k h1
    have hmeet:=YM.Lattice.Corona.meets_sum (hEndE i k).2
      (actualOldRatioOrderedTargetUnionEndpoint432 readE readG anchor hEndE hEndG k j l).1 b
    exact (hmeet.trans (Nat.add_le_add h2 h3)).trans (by simp [Nat.succ_mul];omega)

theorem actualOldRatioOrderedTargetCoverExp432(i j:G)(l:List G)
    (hn:actualOldHalfPathFactor432 E A i j l≠0)(s:ℝ)(hs:0≤s):
    Real.exp (s*(cN b (actualOldRatioOrderedFactorReadUnion432 readE readG i j l):ℝ))≤
      (Real.exp (s*((kE+kE+1)^4:ℕ)))^l.length*
        Real.exp (s*((kG+kG+1)^4:ℕ)):=by
  have h:=actualOldRatioOrderedTargetCoverBound432 E A readE readG anchor b kE kG hb
    hEndE hEndG hRE hRG i j l hn
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) hs
  refine (Real.exp_le_exp.mpr h').trans_eq ?_
  push_cast
  rw [mul_add,Real.exp_add,←Real.exp_nat_mul]
  congr 1
  ring
end
end Step17Source.Occupied.Marked
