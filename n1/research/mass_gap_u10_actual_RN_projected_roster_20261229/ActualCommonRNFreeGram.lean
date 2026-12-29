import XuGap.ActualCommonRNGramHermitian
import Mathlib.Analysis.InnerProductSpace.Completion
noncomputable section
open Set
open scoped InnerProductSpace BigOperators ComplexConjugate
namespace XuGap

def actualFreeGramPair (G:ℕ→ℕ→ℂ) (a b:ℕ→₀ℂ):ℂ:=
   a.sum (fun i c=>b.sum (fun j d=>conj c*d*G i j))

theorem actualFreeGramPair_hermitian (G:ℕ→ℕ→ℂ)
    (hG:∀ i j,conj (G i j)=G j i) (a b:ℕ→₀ℂ):
    conj (actualFreeGramPair G b a)=actualFreeGramPair G a b:=by
  unfold actualFreeGramPair Finsupp.sum
  simp only [map_sum,map_mul,map_star,Complex.conj_conj,hG]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem actualFreeGramPair_add (G:ℕ→ℕ→ℂ) (a b c:ℕ→₀ℂ):
    actualFreeGramPair G (a+b) c=actualFreeGramPair G a c+actualFreeGramPair G b c:=by
  unfold actualFreeGramPair
  rw [Finsupp.sum_add_index']
  · intro i
    simp [Finsupp.sum]
  · intro i x y
    simp only [map_add,add_mul,Finsupp.sum,Finset.sum_add_distrib]

theorem actualFreeGramPair_smul (G:ℕ→ℕ→ℂ) (a b:ℕ→₀ℂ) (r:ℂ):
    actualFreeGramPair G (r•a) b=conj r*actualFreeGramPair G a b:=by
  unfold actualFreeGramPair
  rw [Finsupp.sum_smul_index]
  · unfold Finsupp.sum
    simp only [map_mul,Finset.mul_sum,mul_assoc]
  · intro i
    simp [Finsupp.sum]

/-- Prefix positivity supplies positivity of the actual free word module
without any finite-dimensional truncation of the physical Hilbert space. -/
theorem actualFreeGramPair_nonnegative (G:ℕ→ℕ→ℂ)
    (hG:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)
    (a:ℕ→₀ℂ):0≤(actualFreeGramPair G a a).re:=by
  classical
  let n:=a.support.sup id+1
  have hs:a.support⊆Finset.range n:=by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f:=id) hi))
  have he:actualFreeGramPair G a a=∑ i∈Finset.range n,∑ j∈Finset.range n,conj (a i)*a j*G i j:=by
    unfold actualFreeGramPair
    rw [Finsupp.sum_of_support_subset a hs _ (fun i _=>by simp [Finsupp.sum])]
    apply Finset.sum_congr rfl
    intro i _
    exact Finsupp.sum_of_support_subset a hs _ (fun j _=>by simp)
  rw [he]
  have hh:=hG n (fun i=>a i)
  have hsum:(∑ i:Fin n,∑ j:Fin n,conj (a i)*a j*G i j)=∑ i∈Finset.range n,∑ j∈Finset.range n,conj (a i)*a j*G i j:=by
    calc
      _ = ∑ i:Fin n,∑ j∈Finset.range n,conj (a i)*a j*G i j := by
        apply Finset.sum_congr rfl
        intro i _
        exact Fin.sum_univ_eq_sum_range (fun j=>conj (a i)*a j*G i j) n
      _ = _ := Fin.sum_univ_eq_sum_range (fun i=>∑ j∈Finset.range n,conj (a i)*a j*G i j) n
  rwa [←hsum]

/-- The actual countable Gram preinner product on the free module. The
radical is not removed by assuming positivity definite: Mathlib's
separation quotient removes precisely its seminorm-zero subspace. -/
def actualFreeGramCore (G:ℕ→ℕ→ℂ)
    (hH:∀ i j,conj (G i j)=G j i)
    (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re):
    PreInnerProductSpace.Core ℂ (ℕ→₀ℂ) where
  inner:=actualFreeGramPair G
  conj_inner_symm x y:=actualFreeGramPair_hermitian G hH x y
  re_inner_nonneg x:=actualFreeGramPair_nonnegative G hP x
  add_left:=actualFreeGramPair_add G
  smul_left:=actualFreeGramPair_smul G

#print axioms XuGap.actualFreeGramCore
#print axioms XuGap.actualFreeGramPair_nonnegative
end XuGap
