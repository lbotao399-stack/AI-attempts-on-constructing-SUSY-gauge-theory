import XuGap.OriginalPWindRecurrence944

/-! Original fixed-period magnetic comparison, gap_twisted_pair Eq.(5).
The same scale-dependent amplification factors and winding supports. -/
namespace XuGap
open scoped BigOperators
noncomputable section

theorem originalPWindLevelSum944 (T:ℕ→ℝ)
    (hT:∀ j,0≤T j) (hg:∀ j,2*T j≤T (j+1)) (j:ℕ):
    (∑ i∈Finset.range (j+1), T i)≤2*T j:=by
  induction j with
  |zero=>simp; linarith [hT 0]
  |succ j ih=>
    rw [Finset.sum_range_succ]
    have hh:=hg j
    linarith only [ih,hh]

theorem originalPWindLevelGrowth944 (T:ℕ→ℝ)
    (q:ℝ) (hq:0≤q) (hg:∀ j,q*T j≤T (j+1)) (j:ℕ):
    T 0*q^j≤T j:=by
  induction j with
  |zero=>simp
  |succ j ih=>
    rw [pow_succ,←mul_assoc,mul_comm (T 0*q^j) q]
    exact (mul_le_mul_of_nonneg_left ih hq).trans (hg j)

theorem originalPWindVariable944 (T K:ℕ→ℝ)
    (hT:∀ j,0≤T j) (hK:∀ j,0≤K j) (c q:ℝ)
    (hc:0≤c) (hq:2≤q)
    (hg:∀ j,q*T j≤T (j+1))
    (hamp:∀ j,K j≤Real.exp (c*T j/8))
    (hsmall:Real.exp (-2*(3*c*T 0/8)*(q-1))≤1/2)
    (N:ℕ):
    (∑ j∈Finset.range N,(∏ i∈Finset.range (j+1),K i)*Real.exp (-c*T j))
      ≤2*Real.exp (-3*c*T 0/4):=by
  have h2(j:ℕ):2*T j≤T (j+1):=
    (mul_le_mul_of_nonneg_right hq (hT j)).trans (hg j)
  have hp(j:ℕ): (∏ i∈Finset.range (j+1),K i)≤Real.exp (c*T j/4):=by
    calc
      _≤∏ i∈Finset.range (j+1),Real.exp (c*T i/8):=
        Finset.prod_le_prod (fun i _=>hK i) (fun i _=>hamp i)
      _=Real.exp (∑ i∈Finset.range (j+1),c*T i/8):=by rw [Real.exp_sum]
      _≤_:=by
        apply Real.exp_le_exp.mpr
        simp only [mul_div_assoc,←Finset.mul_sum,←Finset.sum_div]
        have hh:=mul_le_mul_of_nonneg_left (originalPWindLevelSum944 T hT h2 j) hc
        linarith only [hh]
  have hs(j:ℕ):(∏ i∈Finset.range (j+1),K i)*Real.exp (-c*T j)≤
      1^j*Real.exp (-2*(3*c*T 0/8)*q^j):=by
    calc
      _≤Real.exp (c*T j/4)*Real.exp (-c*T j):=
        mul_le_mul_of_nonneg_right (hp j) (Real.exp_nonneg _)
      _=Real.exp (-3*c*T j/4):=by rw [←Real.exp_add];congr 1;ring
      _≤_:=by
        simp only [one_pow,one_mul]
        apply Real.exp_le_exp.mpr
        have hh:=mul_le_mul_of_nonneg_left
          (originalPWindLevelGrowth944 T q (by linarith) hg j) hc
        nlinarith only [hh]
  calc
    _≤∑ j∈Finset.range N,1^j*Real.exp (-2*(3*c*T 0/8)*q^j):=
      Finset.sum_le_sum fun j _=>hs j
    _≤_:=by
      have hh:=originalPWindRecurrence944 q (3*c*T 0/8) 1 (by linarith)
        (by have hh:=hT 0; positivity) (by norm_num) (by simpa using hsmall) N
      convert hh using 2; ring

#print axioms originalPWindLevelSum944
#print axioms originalPWindLevelGrowth944
#print axioms originalPWindVariable944
end
end XuGap
