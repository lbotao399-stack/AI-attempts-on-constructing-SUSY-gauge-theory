import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Push

/-! Actual fixed-parameter P-vs-A winding price from Pair §2 (5).
There is no separate fitted parameter update on P. With the original
T_j=n_j/b_j growing at least geometrically, polynomial per-step
amplification is paid by the true common support tail. -/
noncomputable section
namespace XuGap.ActualStationaryFixedPeriodPrice948
open scoped BigOperators

theorem backward_sum_le (T:ℕ → ℝ) (hT:∀j,0≤T j) (hg:∀j,2*T j≤T (j+1)) (j:ℕ):
    ∑ i∈Finset.range (j+1),T i≤2*T j:=by
  induction j with
  | zero=>simp;linarith [hT 0]
  | succ j ih=>
    rw [Finset.sum_range_succ]
    linarith [hg j]

theorem linear_growth (T:ℕ → ℝ) (hT:1≤T 0) (hg:∀j,2*T j≤T (j+1)) (j:ℕ):
    T 0+j≤T j:=by
  induction j with
  | zero=>simp
  | succ j ih=>push_cast;linarith [hg j]

theorem fixed_period_term (T G:ℕ → ℝ) (c:ℝ) (hc:0<c) (hT:∀j,0≤T j)
    (hg:∀j,2*T j≤T (j+1)) (hG:∀j,0≤G j)
    (hprice:∀j,G j≤Real.exp (c*T j/8)) (j:ℕ):
    (∏ i∈Finset.range (j+1),G i)*Real.exp (-c*T j)≤Real.exp (-(3*c/4)*T j):=by
  have hp:(∏ i∈Finset.range (j+1),G i)≤
      ∏ i∈Finset.range (j+1),Real.exp (c*T i/8):=
    Finset.prod_le_prod (fun i _=>hG i) (fun i _=>hprice i)
  have hexp:(∏ i∈Finset.range (j+1),Real.exp (c*T i/8))=
      Real.exp (c*(∑ i∈Finset.range (j+1),T i)/8):=by
    rw [←Real.exp_sum]
    congr 1
    simp_rw [div_eq_mul_inv]
    rw [←Finset.sum_mul,←Finset.mul_sum]
  rw [hexp] at hp
  have hsum:=backward_sum_le T hT hg j
  calc
    _≤Real.exp (c*(∑ i∈Finset.range (j+1),T i)/8)*Real.exp (-c*T j):=
      mul_le_mul_of_nonneg_right hp (Real.exp_nonneg _)
    _≤_:=by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hsum)]

theorem actual_fixed_period_price (T G:ℕ → ℝ) (c:ℝ) (hc:0<c)
    (hT:1≤T 0) (hg:∀j,2*T j≤T (j+1)) (hG:∀j,0≤G j)
    (hprice:∀j,G j≤Real.exp (c*T j/8)) (N:ℕ):
    ∑ j∈Finset.range N,(∏ i∈Finset.range (j+1),G i)*Real.exp (-c*T j)
      ≤Real.exp (-(3*c/4)*T 0)/(1-Real.exp (-(3*c/4))):=by
  have hT0(j:ℕ):0≤T j:=by linarith [linear_growth T hT hg j,(Nat.cast_nonneg j : 0≤(j:ℝ))]
  let r:=Real.exp (-(3*c/4))
  have hr:0≤r:=Real.exp_nonneg _
  have hr1:r<1:=Real.exp_lt_one_iff.mpr (by linarith)
  have hpoint(j:ℕ):Real.exp (-(3*c/4)*T j)≤Real.exp (-(3*c/4)*T 0)*r^j:=by
    dsimp [r]
    rw [←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h:=linear_growth T hT hg j
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h)]
  calc
    _≤∑ j∈Finset.range N,Real.exp (-(3*c/4)*T 0)*r^j:=
      Finset.sum_le_sum (fun j _=>(fixed_period_term T G c hc hT0 hg hG hprice j).trans (hpoint j))
    _≤Real.exp (-(3*c/4)*T 0)*∑' j:ℕ,r^j:=by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left ((summable_geometric_of_lt_one hr hr1).sum_le_tsum _
        (fun _ _=>pow_nonneg hr _)) (Real.exp_nonneg _)
    _=_:=by rw [tsum_geometric_of_lt_one hr hr1,div_eq_mul_inv];rfl

end XuGap.ActualStationaryFixedPeriodPrice948
end
#print axioms XuGap.ActualStationaryFixedPeriodPrice948.backward_sum_le
#print axioms XuGap.ActualStationaryFixedPeriodPrice948.fixed_period_term
#print axioms XuGap.ActualStationaryFixedPeriodPrice948.actual_fixed_period_price

noncomputable section
namespace XuGap.ActualStationaryFixedPeriodPrice948
open scoped BigOperators

/-- The finite-depth comparison uses precisely the actual backward
recurrence, including the microscopic boundary where the short lists
are equal. No independently tuned parameters appear. -/
theorem backward_unroll (H G E:ℕ → ℝ) (hG:∀j,0≤G j)
    (N:ℕ) (hN:H N≤0) (hstep:∀j<N,H j≤G j*(H (j+1)+E j)):
    H 0≤∑ j∈Finset.range N,(∏ i∈Finset.range (j+1),G i)*E j:=by
  induction N generalizing H G E with
  | zero=>simpa using hN
  | succ N ih=>
    have ht:=ih (fun j=>H (j+1)) (fun j=>G (j+1)) (fun j=>E (j+1))
      (fun j=>hG (j+1)) (by simpa [Nat.add_comm] using hN)
      (fun j hj=>hstep (j+1) (by omega))
    have h0:=hstep 0 (by omega)
    calc
      H 0≤G 0*(H 1+E 0):=h0
      _≤G 0*((∑ j∈Finset.range N,(∏ i∈Finset.range (j+1),G (i+1))*E (j+1))+E 0):=
        mul_le_mul_of_nonneg_left (add_le_add_right ht _) (hG 0)
      _=_:=by
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_add,Finset.prod_range_one]
        rw [mul_add,Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.prod_range_succ' G (j+1)]
        ring

theorem actual_fixed_A_bound (H T G:ℕ → ℝ) (c:ℝ) (hc:0<c)
    (hT:1≤T 0) (hg:∀j,2*T j≤T (j+1)) (hG:∀j,0≤G j)
    (hprice:∀j,G j≤Real.exp (c*T j/8))
    (N:ℕ) (hN:H N≤0)
    (hstep:∀j<N,H j≤G j*(H (j+1)+Real.exp (-c*T j))):
    H 0≤Real.exp (-(3*c/4)*T 0)/(1-Real.exp (-(3*c/4))):=
  (backward_unroll H G (fun j=>Real.exp (-c*T j)) hG N hN hstep).trans
    (actual_fixed_period_price T G c hc hT hg hG hprice N)

end XuGap.ActualStationaryFixedPeriodPrice948
end
#print axioms XuGap.ActualStationaryFixedPeriodPrice948.backward_unroll
#print axioms XuGap.ActualStationaryFixedPeriodPrice948.actual_fixed_A_bound
