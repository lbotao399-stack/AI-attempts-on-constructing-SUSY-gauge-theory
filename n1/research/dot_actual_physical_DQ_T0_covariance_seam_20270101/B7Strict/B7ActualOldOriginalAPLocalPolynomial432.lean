import B7ActualOldOriginalAPLocalPowers432
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! Actual binomial overlap polarity terms are finite polynomials of
the exact original WilsonH. Their interior rows agree through degree 2r+1
on the same source physical links, before controlling the actual tail. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 Polynomial
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

theorem SafeCone.mono {k r:ℕ}{x:Site n}(h:SafeCone k x)(hr:r≤k):SafeCone r x:=by
  induction k generalizing r with
  | zero =>
    have he:r=0:=by omega
    subst r
    exact True.intro
  | succ k ih =>
    by_cases hh:r=k+1
    · simpa only [hh] using h
    · exact ih (h.2 x (Or.inl rfl)) (by omega)

theorem actual_AP_local_aeval (U:Config n)(p:ℂ[X])(i j:Slot n)
    (h:SafeCone p.natDegree i.1):
    aeval (wilsonH U) p i j=aeval (Magnetic.wilsonH U) p i j:=by
  rw [aeval_eq_sum_range,aeval_eq_sum_range]
  simp only [Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  simp only [Matrix.smul_apply]
  rw [actual_AP_local_power U k i j (h.mono (by simpa using (Finset.mem_range.mp hk)))]

def polarityTermPoly (r:ℕ):ℂ[X]:=X*(1-C (1/256:ℂ)*X^2)^r

theorem polarityTermPoly_degree (r:ℕ):(polarityTermPoly r).natDegree≤2*r+1:=by
  unfold polarityTermPoly
  have h:(1-C (1/256:ℂ)*X^2).natDegree≤2:=by
    apply (natDegree_sub_le _ _).trans
    simp only [natDegree_one,zero_le,max_le_iff,true_and]
    exact natDegree_C_mul_X_pow_le _ _
  have hp:((1-C (1/256:ℂ)*X^2)^r).natDegree≤r*2:=
    natDegree_pow_le.trans (Nat.mul_le_mul_left r h)
  exact natDegree_mul_le.trans (by rw [natDegree_X];omega)

theorem polarityTermPoly_eval (H:Op n)(r:ℕ):
    aeval H (polarityTermPoly r)=H*(slack H)^r:=by
  simp [polarityTermPoly,slack,Algebra.algebraMap_eq_smul_one,smul_mul_assoc]

theorem actual_AP_local_polarityTerm (U:Config n)(r:ℕ)(i j:Slot n)
    (h:SafeCone (2*r+1) i.1):
    (wilsonH U*(slack (wilsonH U))^r) i j=
      (Magnetic.wilsonH U*(slack (Magnetic.wilsonH U))^r) i j:=by
  rw [←polarityTermPoly_eval,←polarityTermPoly_eval]
  apply actual_AP_local_aeval
  exact h.mono (polarityTermPoly_degree r)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_local_polarityTerm
