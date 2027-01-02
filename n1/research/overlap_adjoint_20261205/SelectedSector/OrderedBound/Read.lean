import PathMaximum.Extend

/-! Split the valid slots into the ordered source positions followed by the ordered pairs. Every index used by the original modular accessor is strictly below the modulus. -/
namespace XuGap.OrderedBound
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ)

def blocks : Fin k ⊕ (Fin r × Fin 2) ≃ Fin N :=
  ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv).trans (finCongr h)

theorem source_val (i : Fin k) : (blocks h (.inl i)).val = i.val := by
  simp [blocks]

theorem pair_val (j : Fin r) (t : Fin 2) :
    (blocks h (.inr (j,t))).val = k+2*j.val+t.val := by
  simp [blocks,finProdFinEquiv]
  omega

def sources (π : Perm (Fin N)) := ∏ i, f i (π (blocks h (.inl i)))

def pairs (π : Perm (Fin N)) :=
  ∏ j : Fin r, A (π (blocks h (.inr (j,0)))) (π (blocks h (.inr (j,1))))

def sum (h : k + r*2 = N) (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ) :=
  ∑ π : Perm (Fin N), ((Perm.sign π : ℤ):ℂ) * sources h f π * pairs h A π

def divisor (r : ℕ) : ℂ := 2^r * (r.factorial:ℂ)

theorem divisor_ne (s : ℕ) : divisor s ≠ 0 := by
  unfold divisor
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

end

/-! Read the original signed permutation sum, with exactly its prescribed factorial and power of two. The zero-dimensional empty word has value one. -/
section
open ActualFiniteSU2OverlapU01 Matrix Equiv
open scoped Matrix Matrix.Norms.L2Operator
variable {N k r : ℕ} (h : k + r*2 = N)
    (A : Matrix (Fin N) (Fin N) ℂ) (f : Fin k → Fin N → ℂ)

theorem read : orderedWord N k A f = sum h A f / divisor r := by
  by_cases hn : N=0
  · have hk : k=0 := by omega
    have hr : r=0 := by omega
    subst N k r
    simp [sum,sources,pairs,orderedWord,divisor]
  have he : k ≤ N ∧ (N-k)%2=0 := by omega
  have hr : (N-k)/2=r := by omega
  unfold orderedWord
  rw [dif_neg hn,if_pos he]
  dsimp only
  rw [hr]
  unfold sum sources pairs divisor
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  refine congrArg₂ (· * ·) (congrArg (_ * ·) ?_) ?_
  · refine Finset.prod_congr rfl fun i _ => congrArg (fun y => f i (π y)) ?_
    exact Fin.ext (by simp only [source_val,Nat.mod_eq_of_lt (by omega : i.val < N)])
  · refine Finset.prod_congr rfl fun j _ => congrArg₂ (fun y z => A (π y) (π z)) ?_ ?_
    · exact Fin.ext (by simp [pair_val,Nat.mod_eq_of_lt (by omega : k+2*j.val<N)])
    · exact Fin.ext (by simp [pair_val,Nat.mod_eq_of_lt (by omega : k+2*j.val+1<N)])

end

end
end XuGap.OrderedBound
#print axioms XuGap.OrderedBound.blocks
#print axioms XuGap.OrderedBound.source_val
#print axioms XuGap.OrderedBound.pair_val
#print axioms XuGap.OrderedBound.sources
#print axioms XuGap.OrderedBound.pairs
#print axioms XuGap.OrderedBound.sum
#print axioms XuGap.OrderedBound.divisor
#print axioms XuGap.OrderedBound.divisor_ne
#print axioms XuGap.OrderedBound.read
