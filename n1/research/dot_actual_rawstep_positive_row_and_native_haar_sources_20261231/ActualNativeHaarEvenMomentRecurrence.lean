import ActualNativeSU2HaarRotorCoordinates
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Basic

/-! The literal actual Haar moment recursion, using polynomial
coefficient comparison rather than differentiating an integral or
constructing a spherical measure. Even moments suffice since
the actual central Haar symmetry annihilates odd moments. -/
noncomputable section
namespace XuGap.ActualNativeHaarEvenMomentRecurrence
open MeasureTheory Polynomial
open scoped BigOperators Polynomial
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeSU2HaarRotorCoordinates

def mixedMoment (n r:ℕ)(b:Fin 3):ℝ:=
  ∫u:SU2,(-qb u b)^r*(q0 u)^(n-r) ∂gaugeHaar

theorem mixedMoment_integrable (n r:ℕ)(b:Fin 3):
    Integrable (fun u:SU2=>(-qb u b)^r*(q0 u)^(n-r)) gaugeHaar:=
  (((qb_continuous b).neg.pow r).mul (q0_continuous.pow (n-r))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def actualHaarPolynomial (n:ℕ)(b:Fin 3):ℝ[X]:=
  ∑ r ∈ Finset.range (n+1), monomial r ((n.choose r:ℝ)*mixedMoment n r b)

def evenRadialPolynomial (p:ℕ):ℝ[X]:=
  ∑ r ∈ Finset.range (p+1), monomial (2*r) ((p.choose r:ℝ)*haarMoment (2*p))

theorem actualHaarPolynomial_eval (n:ℕ)(b:Fin 3)(s:ℝ):
    (actualHaarPolynomial n b).eval s=
      ∫u:SU2,(q0 u-s*qb u b)^n ∂gaugeHaar:=by
  unfold actualHaarPolynomial
  rw [eval_finsetSum]
  simp only [eval_monomial]
  have hi (r:ℕ):Integrable
      (fun u:SU2=>(n.choose r:ℝ)*s^r*((-qb u b)^r*(q0 u)^(n-r))) gaugeHaar:=
    (mixedMoment_integrable n r b).const_mul _
  calc
    _=∑r∈Finset.range (n+1),∫u:SU2,
        ((n.choose r:ℝ)*s^r*((-qb u b)^r*(q0 u)^(n-r))) ∂gaugeHaar:=by
      apply Finset.sum_congr rfl
      intro r _
      rw [integral_const_mul]
      unfold mixedMoment
      ring
    _=∫u:SU2,∑r∈Finset.range (n+1),
        ((n.choose r:ℝ)*s^r*((-qb u b)^r*(q0 u)^(n-r))) ∂gaugeHaar:=by
      rw [integral_finset_sum _ (fun r _=>hi r)]
    _= _:=by
      apply integral_congr_ae
      filter_upwards with u
      rw [show q0 u-s*qb u b=s*(-qb u b)+q0 u by ring,add_pow]
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_pow]
      ring

theorem evenRadialPolynomial_eval (p:ℕ)(s:ℝ):
    (evenRadialPolynomial p).eval s=(1+s^2)^p*haarMoment (2*p):=by
  unfold evenRadialPolynomial
  rw [eval_finsetSum,add_comm 1 (s^2),add_pow,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp [eval_monomial,pow_mul]
  ring

/-- Haar invariance under the actual native arctan rotor:
the even power cancels the positive square-root
normalization exactly. -/
theorem actual_even_rational_rotor (p:ℕ)(b:Fin 3)(s:ℝ):
    (∫u:SU2,(q0 u-s*qb u b)^(2*p) ∂gaugeHaar)=
      (1+s^2)^p*haarMoment (2*p):=by
  have hs:0<1+s^2:=by positivity
  have hd:Real.sqrt (1+s^2)≠0:=ne_of_gt (Real.sqrt_pos.2 hs)
  have h:=actual_moment_rotor (2*p) b (Real.arctan s)
  rw [Real.cos_arctan,Real.sin_arctan] at h
  have he: (fun u:SU2=>(1 / Real.sqrt (1+s^2)*q0 u-
        s / Real.sqrt (1+s^2)*qb u b)^(2*p))=
      (fun u:SU2=>(q0 u-s*qb u b)^(2*p)/(1+s^2)^p):=by
    funext u
    rw [show 1 / Real.sqrt (1+s^2)*q0 u-
        s / Real.sqrt (1+s^2)*qb u b=(q0 u-s*qb u b)/Real.sqrt (1+s^2) by
          field_simp;ring,div_pow,pow_mul (Real.sqrt (1+s^2)) 2 p,
          Real.sq_sqrt hs.le]
  rw [he] at h
  change (∫u:SU2,(q0 u-s*qb u b)^(2*p)*( (1+s^2)^p)⁻¹ ∂gaugeHaar)=_ at h
  rw [integral_mul_const] at h
  have h' := (mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hs.ne')).mp h
  simpa [mul_comm] using h'

theorem actualHaarPolynomial_identity (p:ℕ)(b:Fin 3):
    actualHaarPolynomial (2*p) b=evenRadialPolynomial p:=by
  apply Polynomial.eq_of_infinite_eval_eq
  have he:∀ s:ℝ,(actualHaarPolynomial (2*p) b).eval s=
      (evenRadialPolynomial p).eval s:=by
    intro s
    rw [actualHaarPolynomial_eval,evenRadialPolynomial_eval,actual_even_rational_rotor]
  have hu:{s:ℝ|(actualHaarPolynomial (2*p) b).eval s=
      (evenRadialPolynomial p).eval s}=Set.univ:=by ext s;simp [he s]
  rw [hu]
  exact Set.infinite_univ

theorem actualHaarPolynomial_second (j:ℕ)(b:Fin 3):
    (actualHaarPolynomial (2*(j+1)) b).coeff 2=
      ((2*(j+1)).choose 2:ℝ)*mixedMoment (2*(j+1)) 2 b:=by
  unfold actualHaarPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single 2]
  · simp
  · intro r _ hr
    simp [hr,Ne.symm hr]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem evenRadialPolynomial_second (j:ℕ):
    (evenRadialPolynomial (j+1)).coeff 2=(j+1:ℝ)*haarMoment (2*(j+1)):=by
  unfold evenRadialPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro r _ hr
    have he:2*r≠2:=by omega
    simp [he,Ne.symm he]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

theorem actualHaar_second_mixed (j:ℕ)(b:Fin 3):
    ((2*(j+1)).choose 2:ℝ)*mixedMoment (2*(j+1)) 2 b=
      (j+1:ℝ)*haarMoment (2*(j+1)):=by
  rw [←actualHaarPolynomial_second,actualHaarPolynomial_identity,evenRadialPolynomial_second]

theorem second_mixed_sum (j:ℕ):
    (∑b:Fin 3,mixedMoment (2*(j+1)) 2 b)=
      haarMoment (2*j)-haarMoment (2*(j+1)):=by
  unfold mixedMoment haarMoment
  rw [←integral_finset_sum]
  · rw [←integral_sub]
    · apply integral_congr_ae
      filter_upwards with u
      have hq:=actual_q_unit u
      rw [show 2*(j+1)-2=2*j by omega]
      simp only [neg_pow,neg_one_sq,one_mul]
      rw [←Finset.sum_mul,show (q0 u)^(2*(j+1))=(q0 u)^(2*j)*(q0 u)^2 by
        rw [show 2*(j+1)=2*j+2 by omega,pow_add]]
      have he:∑b:Fin 3,(qb u b)^2=1-(q0 u)^2:=by linarith
      rw [he]
      ring
    · exact (q0_continuous.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (q0_continuous.pow _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  · intro b _
    exact mixedMoment_integrable _ _ b

theorem choose_even_two (j:ℕ):
    (2*(j+1)).choose 2=(j+1)*(2*j+1):=by
  rw [Nat.choose_two_right,show 2*(j+1)-1=2*j+1 by omega]
  rw [mul_assoc,Nat.mul_div_cancel_left _ (by omega :0<2)]

/-- Exactly the recurrence M_{2j+2}(2j+4)=(2j+1)M_{2j}
of the original normalized Haar trace. -/
theorem actual_haar_even_recurrence (j:ℕ):
    (2*(j:ℝ)+4)*haarMoment (2*(j+1))=(2*(j:ℝ)+1)*haarMoment (2*j):=by
  have h:=Finset.sum_congr (s:=Finset.univ) rfl
    (fun b (_:b∈(Finset.univ:Finset (Fin 3)))=>actualHaar_second_mixed j b)
  rw [←Finset.mul_sum,second_mixed_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul,choose_even_two] at h
  push_cast at h
  have hzero:((j:ℝ)+1)*((2*(j:ℝ)+4)*haarMoment (2*(j+1))-
      (2*(j:ℝ)+1)*haarMoment (2*j))=0:=by linear_combination -h
  have hp:(j:ℝ)+1≠0:=by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hp)

end XuGap.ActualNativeHaarEvenMomentRecurrence
#print axioms XuGap.ActualNativeHaarEvenMomentRecurrence.actual_haar_even_recurrence
