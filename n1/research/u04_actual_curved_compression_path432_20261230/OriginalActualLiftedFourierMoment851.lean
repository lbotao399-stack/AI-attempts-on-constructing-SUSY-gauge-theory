import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Uniform true four-coordinate lifted-displacement exponential price.
The finite sign-and-magnitude roster overcounts zero harmlessly and
includes every lift (not only shortest torus representatives). The
complete price is independent of the truncation. -/
namespace XuGap.ActualLiftedFourierMoment851
open scoped BigOperators
noncomputable section

def liftMagnitude {R:ℕ}(z:Fin 4→Bool×Fin (R+1)):ℝ:=∑i,(z i).2.val

theorem oneCoordinateExpSum (R:ℕ)(a:ℝ)(ha:0<a):
    (∑ z:Bool×Fin (R+1),Real.exp (-a*(z.2.val:ℝ)))≤2/(1-Real.exp (-a)):=by
  have hq:Real.exp (-a)<1:=by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha)
  have hg:HasSum (fun n:ℕ=>Real.exp (-a)^n) (1/(1-Real.exp (-a))):=
    by simpa only [one_div] using hasSum_geometric_of_lt_one (Real.exp_pos _).le hq
  have he (i:Fin (R+1)):Real.exp (-a*(i.val:ℝ))=Real.exp (-a)^i.val:=by rw [←Real.exp_nat_mul]; congr 1; ring
  rw [Fintype.sum_prod_type]
  simp only [he,Fin.sum_univ_eq_sum_range]
  have H: (∑k∈Finset.range (R+1),Real.exp (-a)^k)≤1/(1-Real.exp (-a)):=by
    exact (hg.summable.sum_le_tsum _ (fun _ _=>by positivity)).trans_eq hg.tsum_eq
  simp only [Fintype.sum_bool]
  rw [show 2/(1-Real.exp (-a))=2*(1/(1-Real.exp (-a))) by ring]
  exact (add_le_add H H).trans_eq (by ring)

theorem liftExpSum (R:ℕ)(a:ℝ)(ha:0<a):
    (∑z:Fin 4→Bool×Fin (R+1),Real.exp (-a*liftMagnitude z))≤(2/(1-Real.exp (-a)))^4:=by
  have he (z:Fin 4→Bool×Fin (R+1)):
      Real.exp (-a*liftMagnitude z)=∏i:Fin 4,Real.exp (-a*((z i).2.val:ℝ)):=by
    rw [liftMagnitude,Finset.mul_sum,Real.exp_sum]
  simp_rw [he]
  have hc:=Finset.prod_univ_sum (fun _ : Fin 4=> (Finset.univ:Finset (Bool×Fin (R+1))))
    (fun _ z=>Real.exp (-a*(z.2.val:ℝ)))
  have hpi:Fintype.piFinset (fun _ : Fin 4=>(Finset.univ:Finset (Bool×Fin (R+1))))=Finset.univ:=by ext z; simp
  rw [hpi] at hc
  rw [←hc,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  apply pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _=> (Real.exp_pos _).le)) (oneCoordinateExpSum R a ha)

theorem geometricDenomBound (a:ℝ)(ha:0<a)(ha1:a≤1):
    2/(1-Real.exp (-a))≤4/a:=by
  have hd:0<1-Real.exp (-a):=sub_pos.mpr (by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha))
  have he:1+a≤Real.exp a:=by linarith [Real.add_one_le_exp a]
  have h1:Real.exp (-a)≤1/(1+a):=by
    rw [Real.exp_neg,one_div]
    exact (inv_le_inv₀ (Real.exp_pos a) (show 0<1+a by linarith)).2 he
  have h2:a/2≤1-Real.exp (-a):=by
    have h3:a/2≤a/(1+a):=by
      apply (le_div_iff₀ (show 0<1+a by positivity)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) ha.le]
    have h4:1-1/(1+a)=a/(1+a):=by field_simp; ring
    linarith
  apply (div_le_div_iff₀ hd ha).2
  linarith

theorem liftMomentOne (R:ℕ)(a:ℝ)(ha:0<a)(ha1:a≤1):
    (∑z:Fin 4→Bool×Fin (R+1),(1+liftMagnitude z)*Real.exp (-2*a*liftMagnitude z))≤
      (Real.exp 1/a)*(4/a)^4:=by
  have hp (z:Fin 4→Bool×Fin (R+1)):
      (1+liftMagnitude z)*Real.exp (-2*a*liftMagnitude z)≤(Real.exp 1/a)*Real.exp (-a*liftMagnitude z):=by
    have hz:0≤liftMagnitude z:=Finset.sum_nonneg (fun _ _=>by positivity)
    have h:=Real.pow_div_factorial_le_exp (a*(1+liftMagnitude z)) (mul_nonneg ha.le (by linarith)) 1
    norm_num at h
    rw [mul_add,mul_one,Real.exp_add] at h
    have h1:1+liftMagnitude z≤(Real.exp 1/a)*Real.exp (a*liftMagnitude z):=by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ha).2
      have he:=Real.exp_le_exp.mpr ha1
      nlinarith [mul_le_mul_of_nonneg_right he (Real.exp_pos (a*liftMagnitude z)).le]
    have h2:=mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2*a*liftMagnitude z)).le
    rw [mul_assoc (Real.exp 1/a),←Real.exp_add,show a*liftMagnitude z+(-2*a*liftMagnitude z) = -a*liftMagnitude z by ring] at h2
    exact h2
  have hnon : 0≤2/(1-Real.exp (-a)):=div_nonneg (by norm_num) (sub_nonneg.mpr (by simpa using (Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha)).le))
  calc
    _≤∑z:Fin 4→Bool×Fin (R+1),(Real.exp 1/a)*Real.exp (-a*liftMagnitude z):=Finset.sum_le_sum (fun z _=>hp z)
    _=(Real.exp 1/a)*(∑z:Fin 4→Bool×Fin (R+1),Real.exp (-a*liftMagnitude z)):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left ((liftExpSum R a ha).trans (pow_le_pow_left₀ hnon (geometricDenomBound a ha ha1) 4)) (by positivity)

theorem liftMomentTwo (R:ℕ)(a:ℝ)(ha:0<a)(ha1:a≤1):
    (∑z:Fin 4→Bool×Fin (R+1),(1+liftMagnitude z)^2*Real.exp (-2*a*liftMagnitude z))≤
      (2*Real.exp 1/a^2)*(4/a)^4:=by
  have hn (z:Fin 4→Bool×Fin (R+1)):0≤liftMagnitude z:=Finset.sum_nonneg (fun _ _=>by positivity)
  have hp (z:Fin 4→Bool×Fin (R+1)):
      (1+liftMagnitude z)^2*Real.exp (-2*a*liftMagnitude z)≤(2*Real.exp 1/a^2)*Real.exp (-a*liftMagnitude z):=by
    have h:=Real.pow_div_factorial_le_exp (a*(1+liftMagnitude z)) (mul_nonneg ha.le (by linarith [hn z])) 2
    norm_num at h
    rw [mul_add, mul_one,Real.exp_add] at h
    have h1: (1+liftMagnitude z)^2≤(2*Real.exp 1/a^2)*Real.exp (a*liftMagnitude z):=by
      have ha2 : 0<a^2:=by positivity
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ ha2).2
      have he : Real.exp a≤Real.exp 1:=Real.exp_le_exp.mpr ha1
      have hb:=mul_le_mul_of_nonneg_right he (Real.exp_pos (a*liftMagnitude z)).le
      nlinarith [h,hb]
    have h2:=mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-2*a*liftMagnitude z)).le
    rw [mul_assoc (2*Real.exp 1/a^2),←Real.exp_add,show a*liftMagnitude z+(-2*a*liftMagnitude z) = -a*liftMagnitude z by ring] at h2
    exact h2
  have hnon : 0≤2/(1-Real.exp (-a)):=div_nonneg (by norm_num) (sub_nonneg.mpr (by simpa using (Real.exp_lt_exp.mpr (neg_lt_zero.mpr ha)).le))
  calc
    _≤∑z:Fin 4→Bool×Fin (R+1),(2*Real.exp 1/a^2)*Real.exp (-a*liftMagnitude z):=Finset.sum_le_sum (fun z _=>hp z)
    _=(2*Real.exp 1/a^2)*(∑z:Fin 4→Bool×Fin (R+1),Real.exp (-a*liftMagnitude z)):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left ((liftExpSum R a ha).trans (pow_le_pow_left₀ hnon (geometricDenomBound a ha ha1) 4)) (by positivity)

end
end XuGap.ActualLiftedFourierMoment851
#print axioms XuGap.ActualLiftedFourierMoment851.oneCoordinateExpSum
#print axioms XuGap.ActualLiftedFourierMoment851.liftExpSum
#print axioms XuGap.ActualLiftedFourierMoment851.geometricDenomBound
#print axioms XuGap.ActualLiftedFourierMoment851.liftMomentTwo

#print axioms XuGap.ActualLiftedFourierMoment851.liftMomentOne
