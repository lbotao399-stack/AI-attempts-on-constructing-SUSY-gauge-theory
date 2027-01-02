import ActualOldNativeMixedRowsFiniteOrderTruncate432
import ActualOldNativePhysicalMomentExp432
/-! Proof-engineering separation of p118 normalization. The exact
same source family and original windows are used throughout;
the finite cutoff is only on unused orders for the all-list
budget premise. The physical actual anchors and metric are
supplied by a literal old canonical receiver. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualSelectedGramWindowBinding851 XuGap.ActualFullGramWeighted851 XuGap.ActualPrincipalPathPower851
  XuGap.OriginalActualMixedPhysicalRows432 XuGap.OriginalActualMixedPhysicalRowsBudget432
  XuGap.OriginalActualMixedPhysicalRowsWeighted432 XuGap.OriginalActualMixedPhysicalRowsFixedOrder432
open scoped BigOperators Matrix
noncomputable section
variable {Mark I G R:Type} [Fintype G] [DecidableEq G] [Fintype R]

def actualMixedWeightedRowPrice432 (F:List Mark→Rows G R)(a:R→G)(d:G→G→ℝ)
    (τ:G→ℝ)(γ:ℝ)(l:List Mark)(q:R)(p:G):ℝ:=
  |(F l).L q p|/(τ (a q))^l.length*Real.exp (γ*d (a q) p)

theorem actualMixedFiniteRowsNormalizedPrice432
    (w:Windows I G)(F:List Mark→Rows G R)(a:R→G)(d:G→G→ℝ)(τ:G→ℝ)
    (K p:ℕ)(ρ δ B t:ℝ)
    (hρ:0≤ρ)(hδ:0<δ)(hB:0≤B)(ht:0≤t)(ht1:t≤1)
    (hτ:∀x,0<τ x)(hd:∀x y,0≤d x y)(htri:∀x y q,d x y≤d (a q) x+d (a q) y)
    (htransfer:∀l:List Mark,l.length≤K→∀q:R,∀x:G,
      τ (a q)^l.length≤τ x^l.length*(1+d (a q) x)^p)
    (hRow:∀l:List Mark,l.length≤K→∀q:R,
      ∑x:G,actualMixedWeightedRowPrice432 F a d τ (ρ+δ) l q x≤physicalCap B t l)
    (hCol:∀l:List Mark,l.length≤K→∀x:G,
      ∑q:R,actualMixedWeightedRowPrice432 F a d τ (ρ+δ) l q x≤physicalCap B t l)
    (hf:∀l:List Mark,l.length≤K→∀q:R,|(F l).f q|/(τ (a q))^l.length≤B*t):
    let B1:=B*(p.factorial:ℝ)/δ^p*Real.exp δ
    let C:ℝ:=(2:ℝ)^K*(B1*B1)
    (∀l:List Mark,l.length≤K→l≠[]→∀x:G,∑y:G,weightAbs d ρ (mixedGram w F l) x y≤C*t*(τ x)^l.length)∧
    (∀l:List Mark,l.length≤K→∀x:G,|mixedSource w F l x|≤C*t*(τ x)^l.length):=by
  classical
  intro B1 C
  let M0:ℝ:=(p.factorial:ℝ)/δ^p*Real.exp δ
  have hM:1≤M0:=actualOldNativePhysicalMomentConstantGeOne432 δ hδ p
  have hB1:B1=B*M0:=by unfold B1 M0;ring
  have hB10:0≤B1:=by rw [hB1];positivity
  have hBB:B≤B1:=by rw [hB1];exact le_mul_of_one_le_right hB hM
  let Ft:=actualMixedRowsTruncate432 K F
  let N0:=mixedNormalizedPath w Ft a d ρ τ
  let μ:=fun q x=>(1+d (a q) x)^p
  let Lprice:=actualMixedWeightedRowPrice432 F a d τ (ρ+δ)
  have hmu(q:R)(x:G):0≤μ q x:=by have hh:=hd (a q) x;unfold μ;positivity
  have hAct(l:List Mark)(hl:l.length≤K)(q:R)(x:G)(hx:x∈w.active):
      N0 l q x=|(F l).L q x| *Real.exp (ρ*d (a q) x)/(τ (a q))^l.length:=by
    unfold N0 mixedNormalizedPath nativeRowPath Ft
    rw [actualMixedRowsTruncateEq432 _ _ _ hl]
    simp only [Windows.coeff,hx,if_true]
  have hInact(l:List Mark)(q:R)(x:G)(hx:x∉w.active):N0 l q x=0:=by
    unfold N0 mixedNormalizedPath nativeRowPath
    simp [Windows.coeff,hx]
  have hPricePos(l:List Mark)(q:R)(x:G):0≤Lprice l q x:=by
    unfold Lprice actualMixedWeightedRowPrice432
    exact mul_nonneg (div_nonneg (abs_nonneg _) (pow_nonneg (hτ _).le _)) (Real.exp_nonneg _)
  have hPoint(l:List Mark)(hl:l.length≤K)(q:R)(x:G):N0 l q x≤Lprice l q x:=by
    by_cases hx:x∈w.active
    · rw [hAct l hl q x hx]
      unfold Lprice actualMixedWeightedRowPrice432
      have he:Real.exp (ρ*d (a q) x)≤Real.exp ((ρ+δ)*d (a q) x):=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hδ.le (hd (a q) x)])
      calc
        _=(|(F l).L q x|/(τ (a q))^l.length)*Real.exp (ρ*d (a q) x):=by ring
        _≤_:=mul_le_mul_of_nonneg_left he (div_nonneg (abs_nonneg _) (pow_nonneg (hτ _).le _))
    · rw [hInact l q x hx]
      exact hPricePos l q x
  have hPointμ(l:List Mark)(hl:l.length≤K)(q:R)(x:G):μ q x*N0 l q x≤M0*Lprice l q x:=by
    by_cases hx:x∈w.active
    · rw [hAct l hl q x hx]
      have hm:μ q x≤M0*Real.exp (δ*d (a q) x):=
        actualOldNativePhysicalMomentExp432 δ _ hδ (hd _ _) _
      have h0:0≤|(F l).L q x| *Real.exp (ρ*d (a q) x)/(τ (a q))^l.length:=
        div_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_nonneg _)) (pow_nonneg (hτ _).le _)
      refine (mul_le_mul_of_nonneg_right hm h0).trans_eq ?_
      unfold Lprice actualMixedWeightedRowPrice432
      rw [show (ρ+δ)*d (a q) x=δ*d (a q) x+ρ*d (a q) x by ring,Real.exp_add]
      ring
    · rw [hInact l q x hx,mul_zero]
      exact mul_nonneg (by linarith) (hPricePos l q x)
  have hzero(l:List Mark)(hl:¬l.length≤K)(q:R)(x:G):N0 l q x=0:=by
    unfold N0 mixedNormalizedPath nativeRowPath Ft actualMixedRowsTruncate432
    simp [hl,Windows.coeff]
  have hR(l:List Mark)(q:R):∑x:G,N0 l q x≤physicalCap B1 t l:=by
    by_cases hl:l.length≤K
    · refine (Finset.sum_le_sum (fun x _=>hPoint l hl q x)).trans ((hRow l hl q).trans ?_)
      unfold physicalCap
      split <;> first | exact hBB | exact mul_le_mul_of_nonneg_right hBB ht
    · simp only [hzero l hl,Finset.sum_const_zero]
      exact physicalCap_nonneg _ _ hB10 ht _
  have hC(l:List Mark)(x:G):∑q:R,μ q x*N0 l q x≤physicalCap B1 t l:=by
    by_cases hl:l.length≤K
    · calc
        _≤∑q:R,M0*Lprice l q x:=Finset.sum_le_sum (fun q _=>hPointμ l hl q x)
        _=M0*(∑q:R,Lprice l q x):=by rw [Finset.mul_sum]
        _≤M0*physicalCap B t l:=mul_le_mul_of_nonneg_left (hCol l hl x) (by linarith)
        _=_:=by rw [hB1];unfold physicalCap;split <;> ring
    · simp only [hzero l hl,mul_zero,Finset.sum_const_zero]
      exact physicalCap_nonneg _ _ hB10 ht _
  have hF(l:List Mark)(q:R):|(Ft l).f q|≤τ (a q)^l.length*(B1*t):=by
    by_cases hl:l.length≤K
    · unfold Ft
      rw [actualMixedRowsTruncateEq432 _ _ _ hl]
      refine ((div_le_iff₀ (pow_pos (hτ _) _)).mp (hf l hl q)).trans ?_
      calc
        _≤B1*t*τ (a q)^l.length:=mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hBB ht) (pow_nonneg (hτ _).le _)
        _=_:=by ring
    · unfold Ft actualMixedRowsTruncate432
      simp [hl]
      exact mul_nonneg (pow_nonneg (hτ _).le _) (mul_nonneg hB10 ht)
  constructor
  · intro l hl hn x
    rw [←actualMixedRowsTruncateGram432 w F K l hl]
    have hb:=actual_mixed_row_budget w Ft a d ρ τ l hn μ
      (physicalCap B1 t) (physicalCap B1 t) hρ hτ hmu (physicalCap_nonneg _ _ hB10 ht)
      htri (htransfer l hl) hR hC x
    refine hb.trans ?_
    have hh:=physical_mixed_row_scalar B1 t l hn hB10 ht ht1
    have hpow:(2:ℝ)^l.length≤(2:ℝ)^K:=pow_le_pow_right₀ (by norm_num) hl
    calc
      _≤τ x^l.length*((2:ℝ)^l.length*(B1*B1*t)):=mul_le_mul_of_nonneg_left hh (pow_nonneg (hτ _).le _)
      _≤τ x^l.length*((2:ℝ)^K*(B1*B1*t)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (pow_nonneg (hτ _).le _)
      _=_:=by unfold C;ring
  · intro l hl x
    rw [←actualMixedRowsTruncateSource432 w F K l hl]
    have hb:=actual_mixed_source_budget w Ft a d ρ τ l μ
      (physicalCap B1 t) (fun _=>B1*t) hρ hτ hd (fun _=>by positivity)
      (htransfer l hl) hC x (fun u v q _=>hF v q)
    refine hb.trans ?_
    have hh:=physical_mixed_source_scalar B1 t l hB10 ht ht1
    have hpow:(2:ℝ)^l.length≤(2:ℝ)^K:=pow_le_pow_right₀ (by norm_num) hl
    calc
      _≤τ x^l.length*((2:ℝ)^l.length*(B1*B1*t)):=mul_le_mul_of_nonneg_left hh (pow_nonneg (hτ _).le _)
      _≤τ x^l.length*((2:ℝ)^K*(B1*B1*t)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow (by positivity)) (pow_nonneg (hτ _).le _)
      _=_:=by unfold C;ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualMixedWeightedRowPrice432
#print axioms Step17Source.Occupied.Marked.actualMixedFiniteRowsNormalizedPrice432
