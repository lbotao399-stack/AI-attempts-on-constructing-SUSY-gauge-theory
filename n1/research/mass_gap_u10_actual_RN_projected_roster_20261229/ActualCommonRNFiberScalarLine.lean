import XuGap.ActualCommonRNScalarDiagonal
noncomputable section
open Set MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate BigOperators
namespace XuGap
variable (G:ℕ→ℕ→ℂ)
  (hH:∀ i j,conj (G i j)=G j i)
  (hP:∀ n:ℕ,∀ a:Fin n→ℂ,0≤(∑ i,∑ j,conj (a i)*a j*G i j).re)

def actualGramFiberBasis (i:ℕ):actualGramFiber G hH hP:=
  actualGramFiberWord G hH hP (Finsupp.single i 1)

theorem actualGramFiberBasis_read (i j:ℕ):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    ⟪actualGramFiberBasis G hH hP i,actualGramFiberBasis G hH hP j⟫_ℂ=G i j:=by
  unfold actualGramFiberBasis
  rw [actualGramFiber_read]
  unfold actualFreeGramPair
  rw [Finsupp.sum_single_index (by simp [Finsupp.sum]),
    Finsupp.sum_single_index (by simp)]
  simp

/-- The actual free Gram completion kills exactly the would-be orthogonal
component of a scalar ground word: no separate rank-one fiber assumption. -/
theorem actualGramFiber_scalarLine (i:ℕ) (c:ℂ)
    (h00:G 0 0=1) (h0i:G 0 i=c) (hii:G i i=(‖c‖^2:ℂ)):
    letI:=actualGramFiberNorm G hH hP
    letI:=actualGramFiberInner G hH hP
    actualGramFiberBasis G hH hP i=c•actualGramFiberBasis G hH hP 0:=by
  letI:=actualGramFiberNorm G hH hP
  letI:=actualGramFiberInner G hH hP
  let u:=actualGramFiberBasis G hH hP i
  let v:=actualGramFiberBasis G hH hP 0
  have h1:⟪u,u⟫_ℂ=(‖c‖^2:ℂ):=(actualGramFiberBasis_read G hH hP i i).trans hii
  have h2:⟪v,u⟫_ℂ=c:=(actualGramFiberBasis_read G hH hP 0 i).trans h0i
  have h3:⟪v,v⟫_ℂ=1:=(actualGramFiberBasis_read G hH hP 0 0).trans h00
  have h4:⟪u,v⟫_ℂ=conj c:=by rw [←inner_conj_symm,h2]
  have hn:⟪u-c•v,u-c•v⟫_ℂ=0:=by
    rw [inner_sub_left,inner_sub_right,inner_sub_right,inner_smul_left,inner_smul_left,
      inner_smul_right,inner_smul_right,h1,h2,h3,h4]
    have hc:conj c*c=(‖c‖^2:ℂ):=by
      exact Complex.conj_mul' c
    rw [hc]
    ring
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hn)

#print axioms XuGap.actualGramFiberBasis_read
#print axioms XuGap.actualGramFiber_scalarLine
end XuGap
