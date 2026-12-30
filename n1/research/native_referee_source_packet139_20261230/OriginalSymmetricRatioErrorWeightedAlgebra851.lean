import OriginalSymmetricRatioErrorAlgebra851
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Actual original (10.23) E weighted receiver. Work with one
nonnegative physical weight matrix w (original e^{ρ d}); true
submultiplicative w and D row/col estimates from window source price.
The exact physical E, rather than the symmetrized one-sided defect,
is estimated. -/
namespace XuGap.OriginalSymmetricRatioErrorAlgebra851
open Matrix
open scoped BigOperators
noncomputable section
variable {G:Type*}[Fintype G][DecidableEq G]

def weightedEntries (w A:Matrix G G ℝ):Matrix G G ℝ:=fun i j=>|A i j| *w i j

omit [DecidableEq G] in
theorem physicalWeightedEntriesMul (w A B:Matrix G G ℝ)
    (hw:∀i j,0≤w i j)(htri:∀i j k,w i j≤w i k*w k j)(i j:G):
    weightedEntries w (A*B) i j≤(weightedEntries w A*weightedEntries w B) i j:=by
  unfold weightedEntries
  rw [Matrix.mul_apply,Matrix.mul_apply]
  calc
    _≤(∑k:G,|A i k*B k j|)*w i j:=mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hw i j)
    _=∑k:G,|A i k*B k j| *w i j:=by rw [Finset.sum_mul]
    _≤∑k:G,|A i k*B k j| *(w i k*w k j):=
      Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (htri i j k) (abs_nonneg _))
    _=_:=by apply Finset.sum_congr rfl; intro k _; rw [abs_mul]; ring1

omit [DecidableEq G] in
private theorem physicalWeightedEntriesBoth (w A B:Matrix G G ℝ)
    (hw:∀i j,0≤w i j)(htri:∀i j k,w i j≤w i k*w k j)
    (K L:ℝ)(hK:0≤K)(hL:0≤L)
    (hAr:∀i,∑j:G,weightedEntries w A i j≤K)(hAc:∀j,∑i:G,weightedEntries w A i j≤K)
    (hBr:∀i,∑j:G,weightedEntries w B i j≤L)(hBc:∀j,∑i:G,weightedEntries w B i j≤L):
    (∀i,∑j:G,weightedEntries w (A*B) i j≤K*L)∧
    (∀j,∑i:G,weightedEntries w (A*B) i j≤K*L):=by
  have h0A:∀i j,0≤weightedEntries w A i j:=fun i j=>mul_nonneg (abs_nonneg _) (hw i j)
  have h0B:∀i j,0≤weightedEntries w B i j:=fun i j=>mul_nonneg (abs_nonneg _) (hw i j)
  constructor
  · intro i
    calc
      _≤∑j:G,(weightedEntries w A*weightedEntries w B) i j:=
        Finset.sum_le_sum (fun j _=>physicalWeightedEntriesMul w A B hw htri i j)
      _=∑k:G,weightedEntries w A i k*(∑j:G,weightedEntries w B k j):=by
        simp_rw [Matrix.mul_apply,Finset.mul_sum]; rw [Finset.sum_comm]
      _≤∑k:G,weightedEntries w A i k*L:=
        Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hBr k) (h0A i k))
      _≤_:=by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hAr i) hL
  · intro j
    calc
      _≤∑i:G,(weightedEntries w A*weightedEntries w B) i j:=
        Finset.sum_le_sum (fun i _=>physicalWeightedEntriesMul w A B hw htri i j)
      _=∑k:G,(∑i:G,weightedEntries w A i k)*weightedEntries w B k j:=by
        simp_rw [Matrix.mul_apply,Finset.sum_mul]; rw [Finset.sum_comm]
      _≤∑k:G,K*weightedEntries w B k j:=
        Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_right (hAc k) (h0B k j))
      _≤_:=by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hBc j) hK

theorem actualPhysicalRatioErrorWeightedBoth (A R B w:Matrix G G ℝ)
    (hSym:Aᵀ=A)(hAB:A*B=1)(hw:∀i j,0≤w i j)
    (hs:∀i j,w i j=w j i)(htri:∀i j k,w i j≤w i k*w k j)
    (BA BI ε:ℝ)(hBA:0≤BA)(hBI:0≤BI)(hε:0≤ε)
    (hAr:∀i,∑j:G,weightedEntries w A i j≤BA)(hAc:∀j,∑i:G,weightedEntries w A i j≤BA)
    (hIr:∀i,∑j:G,weightedEntries w B i j≤BI)(hIc:∀j,∑i:G,weightedEntries w B i j≤BI)
    (hDr:∀i,∑j:G,weightedEntries w (windowDefect A R) i j≤ε)
    (hDc:∀j,∑i:G,weightedEntries w (windowDefect A R) i j≤ε):
    (∀i,∑j:G,weightedEntries w (physicalRatioError A R) i j≤(ε+BA*ε*BI)/2)∧
    (∀j,∑i:G,weightedEntries w (physicalRatioError A R) i j≤(ε+BA*ε*BI)/2):=by
  let D:=windowDefect A R
  have ht:∀i j,weightedEntries w Dᵀ i j=weightedEntries w D j i:=by
    intro i j; unfold weightedEntries; rw [Matrix.transpose_apply,hs i j]
  have hTR:∀i,∑j:G,weightedEntries w Dᵀ i j≤ε:=by intro i; simp_rw [ht]; exact hDc i
  have hTC:∀j,∑i:G,weightedEntries w Dᵀ i j≤ε:=by intro j; simp_rw [ht]; exact hDr j
  have h1:=physicalWeightedEntriesBoth w A Dᵀ hw htri BA ε hBA hε hAr hAc hTR hTC
  have h2:=physicalWeightedEntriesBoth w (A*Dᵀ) B hw htri (BA*ε) BI (mul_nonneg hBA hε) hBI h1.1 h1.2 hIr hIc
  have hhalf:0≤(1/2:ℝ):=div_nonneg zero_le_one zero_le_two
  have he:∀i j,weightedEntries w (physicalRatioError A R) i j≤(1/2:ℝ)*
    (weightedEntries w D i j+weightedEntries w (A*Dᵀ*B) i j):=by
    intro i j
    rw [physicalRatioErrorIdentity A R B hSym hAB]
    unfold weightedEntries
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,abs_mul]
    rw [abs_of_nonneg hhalf,mul_assoc,←add_mul]
    apply mul_le_mul_of_nonneg_left _ hhalf
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hw i j)
  constructor
  · intro i
    calc
      _≤∑ j:G,(1/2:ℝ)*(weightedEntries w D i j+weightedEntries w (A*Dᵀ*B) i j):=
        Finset.sum_le_sum (fun j _=>he i j)
      _=(1/2:ℝ)*((∑j:G,weightedEntries w D i j)+∑j:G,weightedEntries w (A*Dᵀ*B) i j):=by
        rw [←Finset.mul_sum,Finset.sum_add_distrib]
      _≤(1/2:ℝ)*(ε+BA*ε*BI):=mul_le_mul_of_nonneg_left (add_le_add (hDr i) (h2.1 i)) hhalf
      _=_:=by ring1
  · intro j
    calc
      _≤∑ i:G,(1/2:ℝ)*(weightedEntries w D i j+weightedEntries w (A*Dᵀ*B) i j):=
        Finset.sum_le_sum (fun i _=>he i j)
      _=(1/2:ℝ)*((∑i:G,weightedEntries w D i j)+∑i:G,weightedEntries w (A*Dᵀ*B) i j):=by
        rw [←Finset.mul_sum,Finset.sum_add_distrib]
      _≤(1/2:ℝ)*(ε+BA*ε*BI):=mul_le_mul_of_nonneg_left (add_le_add (hDc j) (h2.2 j)) hhalf
      _=_:=by ring1
end
end XuGap.OriginalSymmetricRatioErrorAlgebra851
#print axioms XuGap.OriginalSymmetricRatioErrorAlgebra851.physicalWeightedEntriesMul
#print axioms XuGap.OriginalSymmetricRatioErrorAlgebra851.actualPhysicalRatioErrorWeightedBoth
