import Step05ActualOriginalPhysicalPriorMonomialDerivative432

/-! Entire real physical one-parameter monomial Taylor series
with factorial coefficient price. Multiplication preserves the
true ordered Cauchy coefficients and adds physical path lengths;
no uncontrolled combinatorial loss in degree. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open scoped BigOperators

def rawTopConv432(a b:ℕ→ℝ)(k:ℕ):ℝ:=∑j∈Finset.range (k+1),a j*b (k-j)

structure RawTopExpSeries432(f:ℝ→ℝ)(c:ℕ→ℝ)(C B:ℝ):Prop where
  hC:0≤C
  hB:0≤B
  series:∀w:ℝ,HasSum (fun k=>w^k*c k) (f w)
  price:∀k,‖c k‖≤C*(B^k/(k.factorial:ℝ))

theorem rawTopExpSeriesMass432 {f:ℝ→ℝ}{c:ℕ→ℝ}{C B:ℝ}
    (h:RawTopExpSeries432 f c C B)(w:ℝ):Summable (fun k=>‖w^k*c k‖):=by
  refine Summable.of_nonneg_of_le (fun _=>norm_nonneg _) ?_
    ((Real.summable_pow_div_factorial (|w| *B)).mul_left C)
  intro k
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  have hb:=mul_le_mul_of_nonneg_left (h.price k) (pow_nonneg (abs_nonneg w) k)
  rw [Real.norm_eq_abs] at hb
  exact hb.trans_eq (by rw [mul_pow];ring)

theorem rawTopExpSeriesMul432 {f g:ℝ→ℝ}{c d:ℕ→ℝ}{C D B E:ℝ}
    (hf:RawTopExpSeries432 f c C B)(hg:RawTopExpSeries432 g d D E):
    RawTopExpSeries432 (f*g) (rawTopConv432 c d) (C*D) (B+E):=by
  refine ⟨mul_nonneg hf.hC hg.hC,add_nonneg hf.hB hg.hB,?_,?_⟩
  · intro w
    have h:=hasSum_sum_range_mul_of_summable_norm (rawTopExpSeriesMass432 hf w) (rawTopExpSeriesMass432 hg w)
    rw [(hf.series w).tsum_eq,(hg.series w).tsum_eq] at h
    have he:(fun k=>∑j∈Finset.range (k+1),(w^j*c j)*(w^(k-j)*d (k-j)))=
       (fun k=>w^k*rawTopConv432 c d k):=by
      funext k
      unfold rawTopConv432
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj':j≤k:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc
        _=w^j*w^(k-j)*(c j*d (k-j)):=by ring
        _=_:=by rw [←pow_add,Nat.add_sub_of_le hj']
    rw [he] at h
    exact h
  · intro k
    unfold rawTopConv432
    calc
      _≤∑j∈Finset.range (k+1),‖c j*d (k-j)‖:=norm_sum_le _ _
      _≤∑j∈Finset.range (k+1),(C*(B^j/(j.factorial:ℝ)))*(D*(E^(k-j)/((k-j).factorial:ℝ))):=by
        apply Finset.sum_le_sum
        intro j hj
        exact (norm_mul_le _ _).trans (mul_le_mul (hf.price j) (hg.price (k-j))
          (norm_nonneg _) (mul_nonneg hf.hC (div_nonneg (pow_nonneg hf.hB _) (by positivity))))
      _=(C*D)*(∑j∈Finset.range (k+1),(B^j/(j.factorial:ℝ))*(E^(k-j)/((k-j).factorial:ℝ))):=by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        ring
      _=_:=by rw [rawTopRealExpCoeffConvolution432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopExpSeriesMass432
#print axioms Step17Source.Occupied.Marked.rawTopExpSeriesMul432
