import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Tactic
namespace XuGap
noncomputable section
open Matrix
open scoped BigOperators
variable {n m:Type} [Fintype n] [Fintype m]
/-- Each complete row insertion is quadratic in the actual complex row
and its paired antilinear partner. The rank-one Gram is the corresponding
positive coordinate; no inverse or nonzero-rank hypothesis. -/
def actualCompleteRowGram {r:Type} (H:Matrix r n ℂ)(i:r):Matrix n n ℂ:=
  Matrix.of fun j k=>star (H i j)*H i k
omit [Fintype n] in
/-- Summing the actual complete-row Gram over the full literal frame is the
true conjugate Gram, not a chosen spectral representative. -/
theorem actualCompleteRowGramSum {r:Type} [Fintype r] [DecidableEq r]
    (H:Matrix r n ℂ):∑ i,actualCompleteRowGram H i=H.conjTranspose*H:=by
  ext j k
  simp [actualCompleteRowGram,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.sum_apply]
/-- The complete two-line derivative can be evaluated using the same
bilinear coefficient on the true two conjugate Gram matrices. The map L
is the complete retained exterior coefficient, linear in each rank-one
row Gram because the two paired signs are included on the same list.
No absolute value of an individual Wick pairing is taken. -/
theorem actualCompletePairGramRead (H:Matrix n n ℂ)(K:Matrix m m ℂ)
    (L:Matrix n n ℂ →ₗ[ℝ] (Matrix m m ℂ →ₗ[ℝ] ℝ)):
    (∑ i,∑ j,L (actualCompleteRowGram H i) (actualCompleteRowGram K j))=
      L (H.conjTranspose*H) (K.conjTranspose*K):=by
  classical
  simp_rw [←map_sum]
  rw [actualCompleteRowGramSum,←LinearMap.sum_apply,←map_sum,actualCompleteRowGramSum]
omit [Fintype n] [Fintype m] in
/-- Spectral filter complete source on all true height projections. The
positivity hPos is precisely the original complete-pair source positivity
after summing paired eigenbasis rows (all retained output included). -/
theorem actualCompletePairFilterDominance {α β:Type} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (E:α→Matrix n n ℂ)(F:β→Matrix m m ℂ)
    (g:α→ℝ)(h:β→ℝ)(I:Finset α)(J:Finset β)(γ:ℝ)(hγ:0≤γ)
    (L:Matrix n n ℂ →ₗ[ℝ] (Matrix m m ℂ →ₗ[ℝ] ℝ))
    (hPos:∀ i j,0≤L (E i) (F j))
    (hg:∀ i∈I,γ≤g i)(hh:∀ j∈J,γ≤h j):
    γ^4*(∑ i∈I,∑ j∈J,L (E i) (F j))≤
      L (∑ i,(g i)^2 • E i) (∑ j,(h j)^2 • F j):=by
  let d:=fun i j=>(h j)^2*((g i)^2*L (E i) (F j))
  have hp(i j):0≤d i j:=mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hPos i j))
  have hsub:γ^4*(∑ i∈I,∑ j∈J,L (E i) (F j))≤∑ i∈I,∑ j∈J,d i j:=by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun i hi=>?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j hj=>?_)
    have h1:γ^2≤(g i)^2:=pow_le_pow_left₀ hγ (hg i hi) 2
    have h2:γ^2≤(h j)^2:=pow_le_pow_left₀ hγ (hh j hj) 2
    calc
      γ^4*L (E i) (F j)=(γ^2*γ^2)*L (E i) (F j):=by ring
      _≤((g i)^2*(h j)^2)*L (E i) (F j):=mul_le_mul_of_nonneg_right
        (mul_le_mul h1 h2 (sq_nonneg _) (sq_nonneg _)) (hPos i j)
      _=d i j:=by unfold d;ring
  have hu:(∑ i∈I,∑ j∈J,d i j)≤∑ i,∑ j,d i j:=by
    calc
      _≤∑ i∈I,∑ j,d i j:=Finset.sum_le_sum fun i _=>
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J) (fun j _ _=>hp i j)
      _≤_:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ I) (fun i _ _=>Finset.sum_nonneg fun j _=>hp i j)
  refine hsub.trans (hu.trans (le_of_eq ?_))
  simp_rw [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
  exact Finset.sum_comm
#print axioms actualCompleteRowGramSum
#print axioms actualCompletePairGramRead
#print axioms actualCompletePairFilterDominance
end
end XuGap
