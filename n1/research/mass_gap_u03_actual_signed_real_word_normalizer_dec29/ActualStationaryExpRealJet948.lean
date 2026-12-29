import XuGap.ActualStationaryExpJetTail948

/-! Actual nonlinear real log path: keep its curvature-driven
second Taylor coefficient. Uniform third-order error after the
literal exponential, with noncommuting square cross terms. -/
noncomputable section
namespace XuGap.ActualStationaryExpRealJet948
open NormedSpace
open XuGap.ActualStationaryExpJetTail948
variable {A:Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormOneClass A] [CompleteSpace A] [NormedAlgebra ℝ A] in theorem square_difference_bound (x y:A):
    ‖x^2-y^2‖≤‖x-y‖*(‖x‖+‖y‖):=by
  have e:x^2-y^2=(x-y)*x+y*(x-y):=by noncomm_ring
  rw [e]
  calc
    _≤‖(x-y)*x‖+‖y*(x-y)‖:=norm_add_le _ _
    _≤‖x-y‖*‖x‖+‖y‖*‖x-y‖:=add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _= _:=by ring

omit [NormOneClass A] [CompleteSpace A] in theorem linear_difference_bound (x a b:A) (t K:ℝ) (hK:0≤K) (ht:|t| ≤1)
    (h:‖x-t • a-t^2 • b‖≤K*|t| ^3):
    ‖x-t • a‖≤(‖b‖+K)*|t| ^2:=by
  have he:x-t • a=(x-t • a-t^2 • b)+t^2 • b:=by abel
  rw [he]
  calc
    _≤‖x-t • a-t^2 • b‖+‖t^2 • b‖:=norm_add_le _ _
    _≤K*|t| ^3+|t| ^2*‖b‖:=by
      rw [norm_smul,Real.norm_eq_abs,abs_pow]
      exact add_le_add_right h _
    _≤_:=by nlinarith [mul_nonneg (mul_nonneg hK (sq_nonneg |t|)) (sub_nonneg.mpr ht)]

theorem real_edge_jet (x a b:A) (t K L:ℝ) (hK:0≤K) (ht:|t| ≤1)
    (hx:‖x‖≤1/2) (hsize:‖x‖≤L*|t|)
    (h:‖x-t • a-t^2 • b‖≤K*|t| ^3):
    ‖exp ℝ x-(1+t • a+t^2 • (b+(1/2:ℝ) • a^2))‖≤
      (2*L^3+K+(1/2)*(‖b‖+K)*(L+‖a‖))*|t| ^3:=by
  let y:=t • a
  have hdiff:=linear_difference_bound x a b t K hK ht h
  have hy:‖y‖=|t| * ‖a‖:=by rw [show y=t • a from rfl,norm_smul,Real.norm_eq_abs]
  have hsq:y^2=t^2 • a^2:=by simp [y,pow_two,smul_mul_smul_comm,smul_smul]
  have hs:=square_difference_bound x y
  have hsqBound:‖x^2-y^2‖≤(‖b‖+K)*(L+‖a‖)*|t| ^3:=by
    refine hs.trans ?_
    have h1:‖x-y‖≤(‖b‖+K)*|t| ^2:=hdiff
    have h2:‖x‖+‖y‖≤(L+‖a‖)*|t|:=by rw [hy]; linarith
    have hh:=mul_le_mul h1 h2 (by positivity) (by positivity)
    convert hh using 1; ring
  have he:exp ℝ x-(1+t • a+t^2 • (b+(1/2:ℝ) • a^2))=
      (exp ℝ x-(1+x+(1/2:ℝ) • x^2))+(x-t • a-t^2 • b)+(1/2:ℝ) • (x^2-y^2):=by
    rw [hsq,smul_add,smul_sub,smul_smul,smul_smul]
    module
  rw [he]
  have htail:‖exp ℝ x-(1+x+(1/2:ℝ) • x^2)‖≤2*L^3*|t| ^3:=by
    refine (exp_tail_bound x hx).trans ?_
    have hh:=pow_le_pow_left₀ (norm_nonneg x) hsize 3
    rw [mul_pow] at hh
    linarith
  calc
    _≤‖exp ℝ x-(1+x+(1/2:ℝ) • x^2)‖+‖x-t • a-t^2 • b‖+
      ‖(1/2:ℝ) • (x^2-y^2)‖:=(norm_add_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _≤2*L^3*|t| ^3+K*|t| ^3+(1/2)*((‖b‖+K)*(L+‖a‖)*|t| ^3):=by
      rw [norm_smul]
      norm_num
      exact add_le_add (add_le_add htail h) (mul_le_mul_of_nonneg_left hsqBound (by norm_num))
    _=_:=by ring

end XuGap.ActualStationaryExpRealJet948
end
#print axioms XuGap.ActualStationaryExpRealJet948.square_difference_bound
#print axioms XuGap.ActualStationaryExpRealJet948.linear_difference_bound
#print axioms XuGap.ActualStationaryExpRealJet948.real_edge_jet
