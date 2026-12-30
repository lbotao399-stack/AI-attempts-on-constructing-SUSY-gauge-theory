import Mathlib
namespace XuGap.ActualProperMassGrade851
open scoped BigOperators
noncomputable section
variable {I:Type*} [Fintype I]
/-- Every homogeneous genuine source product of total proper mass grade at
least two has its two strikes, including one factor with grade two.
No graph-tree arity loss is needed when the common physical h envelope
bounds the actual occupied mass factors. -/
theorem actual_two_strike_power (h:I→ℝ)(g:I→ℕ)(r:ℝ)
    (hr:0≤r ∧ r≤1)(hh:∀ j,0≤h j ∧ h j≤r)(hg:2≤∑j,g j):
    (∏ j,h j^(g j))≤r^2:=by
  calc
    _≤∏ j,r^(g j):=Finset.prod_le_prod (fun j _=>pow_nonneg (hh j).1 _)
      (fun j _=>pow_le_pow_left₀ (hh j).1 (hh j).2 _)
    _=r^(∑ j,g j):=by rw [Finset.prod_pow_eq_pow_sum]
    _≤r^2:=pow_le_pow_of_le_one hr.1 hr.2 hg
/-- The degree r≥2 estimate applies termwise to the actual registered
finite homogeneous coefficients without replacing the signed family
by an unmarked positive probability. -/
theorem actual_two_strike_signed_sum (W:I→ℂ)(h:ℝ)(g:I→ℕ)
    (hh:0≤h ∧ h≤1)(hg:∀ j,2≤g j):
    ‖∑ j,W j*(h:ℂ)^(g j)‖≤h^2*(∑ j,‖W j‖):=by
  apply (norm_sum_le _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hh.1]
  calc
    _≤‖W j‖*h^2:=mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.1 hh.2 (hg j)) (norm_nonneg _)
    _=_:=mul_comm _ _
/-- The strict actual ordinary marked tail on variable ratios. The physical
dilation factors cancel before summing, not a new constant at each stage. -/
theorem actual_strict_tail (L q : ℕ→ℝ)(N:ℕ)
    (hL:∀ i<N,0≤L i)(hq:∀ i<N,0≤q i)
    (hstrict:∀ i<N,q i*(L i)^2≤1/2):
    (∏ i∈Finset.range N,q i)*(∏ i∈Finset.range N,L i)^2≤(1/2:ℝ)^N:=by
  induction N with
  | zero => simp
  | succ N ih =>
    have h0:=ih (fun i hi=>hL i (Nat.lt_succ_of_lt hi))
      (fun i hi=>hq i (Nat.lt_succ_of_lt hi)) (fun i hi=>hstrict i (Nat.lt_succ_of_lt hi))
    have h1:=hstrict N (Nat.lt_succ_self N)
    have hn:0≤q N*(L N)^2:=mul_nonneg (hq N (Nat.lt_succ_self N)) (sq_nonneg _)
    rw [Finset.prod_range_succ,Finset.prod_range_succ,pow_succ]
    calc
      _=( (∏ i∈Finset.range N,q i)*(∏ i∈Finset.range N,L i)^2)*(q N*(L N)^2):=by ring
      _≤(1/2:ℝ)^N*(1/2):=mul_le_mul h0 h1 hn (by positivity)
end
end XuGap.ActualProperMassGrade851
#print axioms XuGap.ActualProperMassGrade851.actual_strict_tail
#print axioms XuGap.ActualProperMassGrade851.actual_two_strike_power
#print axioms XuGap.ActualProperMassGrade851.actual_two_strike_signed_sum
