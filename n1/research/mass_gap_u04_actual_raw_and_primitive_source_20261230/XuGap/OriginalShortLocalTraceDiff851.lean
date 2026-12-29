import XuGap.OriginalShortLocalTraceSeries851
namespace XuGap.NativeSchwartz
noncomputable section
open Matrix
open scoped BigOperators Matrix
variable {I:Type*}[Fintype I][DecidableEq I]
/-- Both actual analytic wave perturbations on the same fixed target
have the same small uniform rate. Difference of powers uses exactly
one changed occurrence, counted n+1 times. -/
theorem originalShortLocalPowerDiff851
    (E F:Matrix I I ℂ)(r:ℝ)(hr:0≤r)
    (hE:∀ i,∑ j,‖E i j‖≤r)(hF:∀ j,∑ i,‖F i j‖≤r)(n:ℕ):
    originalShortEntryTotal851 (E^(n+1)-F^(n+1))≤
      (n+1:ℝ)*originalShortEntryTotal851 (E-F)*r^n:=by
  induction n with
  | zero=>simp
  | succ n ih=>
    have e:E^(n+2)-F^(n+2)=(E^(n+1)-F^(n+1))*E+F^(n+1)*(E-F):=by
      rw [show n+2=n+1+1 by omega,pow_succ E,pow_succ F,Matrix.sub_mul,Matrix.mul_sub]
      abel
    -- Use the opposite power orientation for the term carrying F.
    have e':E^(n+2)-F^(n+2)=(E^(n+1)-F^(n+1))*E+F^(n+1)*(E-F):=e
    have hcol (k:ℕ)(j:I):∑ i,‖(F^k) i j‖≤r^k:=by
      induction k with
      | zero=>
        simp only [pow_zero,Matrix.one_apply,apply_ite norm,norm_one,norm_zero]
        simp
      | succ k hk=>
        rw [pow_succ']
        calc
          _≤∑ i,∑ l,‖F i l*(F^k) l j‖:=Finset.sum_le_sum fun i _=>by
            rw [Matrix.mul_apply];exact norm_sum_le _ _
          _=∑ l,∑ i,‖F i l‖*‖(F^k) l j‖:=by simp_rw [norm_mul];exact Finset.sum_comm
          _≤∑ l,r*‖(F^k) l j‖:=Finset.sum_le_sum fun l _=>by
            rw [←Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (hF l) (norm_nonneg _)
          _≤r*r^k:=by rw [←Finset.mul_sum];exact mul_le_mul_of_nonneg_left hk hr
          _=_:=by rw [pow_succ']
    rw [e']
    have h1:=originalShortEntryTotal_mulRight851 (E^(n+1)-F^(n+1)) E r hE
    have h2:=originalShortEntryTotal_mulLeft851 (F^(n+1)) (E-F) (r^(n+1)) (hcol (n+1))
    have h3:=originalShortEntryTotal_add851 ((E^(n+1)-F^(n+1))*E) (F^(n+1)*(E-F))
    have h4:=mul_le_mul_of_nonneg_right ih hr
    calc
      _≤_:=h3
      _≤(↑n+1)*originalShortEntryTotal851 (E-F)*r^n*r+
          r^(n+1)*originalShortEntryTotal851 (E-F):=
        add_le_add (h1.trans h4) h2
      _=_:=by push_cast;rw [pow_succ r];ring
#print axioms originalShortLocalPowerDiff851
end
end XuGap.NativeSchwartz
