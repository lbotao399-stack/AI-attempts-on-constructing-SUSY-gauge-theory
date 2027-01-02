import Paper.PairSign
import Paper.Physical

/-! # Selecting ordered pairs in the original exterior algebra

For each selected pair insert the ordered product minus one.
A set, rather than a multiset, is essential in the sign theorem. -/

namespace Paper.PairFlip
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
noncomputable section
variable {ι n : Type} [DecidableEq ι] [DecidableEq n] (e : ι × Bool ≃ n)

/-- The two generators in the order of the charge form. -/
def pair (i : ι) : Grass n := gen (e (i,false)) * gen (e (i,true))

lemma mask_insert {s : Finset ι} {i : ι} (hi : i ∉ s) :
    mask e (insert i s) = mask e {i}+mask e s := by
  unfold mask
  rw [diagonal_add]
  congr 1
  funext p
  by_cases h : (e.symm p).1=i <;> simp [h,hi]

lemma mask_empty : mask e ∅ = 0 := by simp [mask]
lemma mask_all [Fintype ι] : mask e Finset.univ = 1 := by simp [mask]

variable [Fintype ι] [Fintype n]

lemma single_form (i : ι) (r : ℂ) :
    form (r • (pairing e * mask e {i})) = r • pair e i := by
  unfold form
  rw [← e.sum_comp,Fintype.sum_prod_type]
  have f (p : n) :
      (∑ q, (r • (pairing e * mask e {i})) p q • (gen p * gen q)) =
      (r * pairing e p (e (i,true))) • (gen p * gen (e (i,true))) +
      (r * pairing e p (e (i,false))) • (gen p * gen (e (i,false))) := by
    rw [← e.sum_comp,Fintype.sum_prod_type,Finset.sum_eq_single i]
    · simp [mask,mul_diagonal]
    · intro j _ hj
      simp [mask,mul_diagonal,hj]
    simp
  simp only [f]
  rw [Finset.sum_eq_single i]
  · simp [pairing_apply,pair]
    rw [gen_swap (e (i,true))]
    module
  · intro j _ hj
    simp [pairing_apply,hj]
  simp

lemma single (i : ι) (r : ℂ) :
    gaussianOn (r • (pairing e * mask e {i})) = 1 + r • pair e i := by
  have hn : 2 ≤ Fintype.card n + 1 := by
    haveI : Nonempty n := ⟨e (i,true)⟩
    have := Fintype.card_pos (α:=n)
    omega
  have z : (r • pair e i)^2=0 := by
    rw [pow_two,smul_mul_smul_comm,pair,← mul_assoc,mul_assoc (gen _) (gen _) (gen _),
      gen_swap (e (i,true)),mul_neg,← mul_assoc,gen_sq,zero_mul,neg_zero,zero_mul,smul_zero]
  simp only [gaussianOn,single_form]
  rw [← Finset.sum_subset (Finset.range_mono hn)]
  · simp [Finset.sum_range_succ]
  · intro k _ hk
    have m : 2 ≤ k := le_of_not_gt (mt Finset.mem_range.mpr hk)
    rw [pow_eq_zero_of_le m z,smul_zero]

omit [Fintype ι] in
lemma empty : gaussianOn (0 : Matrix n n ℂ)=1 := by
  rw [gaussianOn,Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [form,zero_pow hk]
  simp

/-- The product of the subtracted pairs indexed by s. -/
def term (s : Finset ι) : Grass n :=
  (-1:ℂ)^s.card • gaussianOn (-(pairing e * mask e s))

omit [Fintype ι] in
lemma term_empty : term e ∅=1 := by simp [term,mask_empty,empty]

theorem term_insert {s : Finset ι} {i : ι} (hi : i ∉ s) :
    term e (insert i s) = (pair e i-1) * term e s := by
  have q := single e i (-1)
  rw [neg_smul,one_smul,neg_smul,one_smul] at q
  rw [term,term,mask_insert e hi,mul_add,neg_add,Berezin.gaussian_add,q,
    Finset.card_insert_of_notMem hi,pow_succ,← smul_smul,neg_smul,one_smul,
    ← neg_mul,neg_add,neg_neg,add_comm,← sub_eq_add_neg,mul_smul_comm]

variable {N : ℕ+}

/-- The coefficient in the orientation of unit mass. No background
Pfaffian occurs in the denominator. -/
def coefficient (cut : Lattice N) (U : GaugeField N) (s : Finset (Pair N)) : ℂ :=
  berezin (gaussian (onSpin chargeConj * overlap cut U) * term (pairs N) s) / massIntegral N

theorem positive_term (cut : Lattice N) (U : GaugeField N) (h : Regular U) (s : Finset (Pair N)) :
    0 ≤ coefficient cut U s := by
  have p := nonnegative cut U h s
  change 0 ≤ berezinOn (gaussianOn (onSpin chargeConj * overlap cut U) * term (pairs N) s) /
    massIntegral N
  rw [term,← charge_pairing,mul_smul_comm,← Berezin.gaussian_add,← sub_eq_add_neg,
    ← Matrix.mul_sub,map_smul,smul_eq_mul,mul_div_assoc]
  exact p

end
end Paper.PairFlip
