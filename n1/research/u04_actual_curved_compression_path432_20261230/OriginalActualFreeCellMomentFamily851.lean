import OriginalActualFreeCellPathMoment851
import Mathlib.Tactic

/-! Actual complete Fourier coefficient path moment 0,1,2 (and the
literal general finite moment receiver). The one same lifted internal
label embedding pays every path before endpoint summation. -/
namespace XuGap.ActualFreeCellMomentFamily851
open ActualFreeCellPathMoment851 ActualLiftedDisplacementRoster851 ActualLiftedFourierMoment851
open scoped BigOperators
noncomputable section
variable {P:Type}[Fintype P]

omit [Fintype P] in
theorem actualFreeCellPointMoment {R:ℕ}(z:P→LiftDisplacement R)(coef:P→ℂ)(len:P→ℝ)
    (mu a0 l0 B:ℝ)(_hmu:0<mu)(ha0:0≤a0)(_hl0:0≤l0)(hB:0≤B)
    (hlen:∀p,0≤len p ∧ len p≤l0*(1+displacementSize (z p)))
    (hdec:∀p,‖coef p‖≤B*Real.exp (-3*mu*displacementSize (z p)))
    (hreserve:a0*l0≤mu)(k:ℕ)(p:P):
    ‖coef p‖*(len p)^k*Real.exp (a0*len p)≤
      B*l0^k*Real.exp mu*((1+displacementSize (z p))^k*Real.exp (-2*mu*displacementSize (z p))):=by
  let s:=displacementSize (z p)
  have hs:0≤s:=displacementSize_nonneg _
  have hs1:0≤1+s:=by linarith
  have hpow:len p^k≤l0^k*(1+s)^k:=by
    have ht : len p≤l0*(1+s):=(hlen p).2
    exact (pow_le_pow_left₀ (hlen p).1 ht k).trans_eq (mul_pow _ _ _)
  have hw:a0*len p≤mu*(1+s):=(mul_le_mul_of_nonneg_left (hlen p).2 ha0).trans
    (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hreserve hs1)
  have hm:=mul_le_mul (hdec p) hpow (pow_nonneg (hlen p).1 k) (by positivity : 0≤B*Real.exp (-3*mu*s))
  have h2:=mul_le_mul hm (Real.exp_le_exp.mpr hw) (Real.exp_pos _).le (by positivity : 0≤B*Real.exp (-3*mu*s)*(l0^k*(1+s)^k))
  have he:Real.exp (-3*mu*s)*Real.exp (mu*(1+s))=Real.exp mu*Real.exp (-2*mu*s):=by
    rw [←Real.exp_add,←Real.exp_add]; congr 1; ring
  calc
    _≤B*Real.exp (-3*mu*s)*(l0^k*(1+s)^k)*Real.exp (mu*(1+s)):=h2
    _=B*l0^k*(1+s)^k*(Real.exp (-3*mu*s)*Real.exp (mu*(1+s))):=by ring
    _=_:=by rw [he]; ring

theorem actualFreeCellMomentFamily (R D:ℕ)(z:P→LiftDisplacement R)(label:P→Fin D)
    (hinj:Function.Injective (fun p:P=>(z p,label p)))(coef:P→ℂ)(len:P→ℝ)
    (mu a0 l0 B:ℝ)(hmu:0<mu)(ha0:0≤a0)(hl0:0≤l0)(hB:0≤B)
    (hlen:∀p,0≤len p ∧ len p≤l0*(1+displacementSize (z p)))
    (hdec:∀p,‖coef p‖≤B*Real.exp (-3*mu*displacementSize (z p)))
    (hreserve:a0*l0≤mu)(k:ℕ):
    (∑p,‖coef p‖*(len p)^k*Real.exp (a0*len p))≤
      B*l0^k*Real.exp mu*((D:ℝ)*(∑w:Fin 4→Bool×Fin (R+1),(1+liftMagnitude w)^k*Real.exp (-2*mu*liftMagnitude w))):=by
  calc
    _≤∑p,B*l0^k*Real.exp mu*((1+displacementSize (z p))^k*Real.exp (-2*mu*displacementSize (z p))):=
      Finset.sum_le_sum (fun p _=>actualFreeCellPointMoment z coef len mu a0 l0 B hmu ha0 hl0 hB hlen hdec hreserve k p)
    _=B*l0^k*Real.exp mu*(∑p,(1+displacementSize (z p))^k*Real.exp (-2*mu*displacementSize (z p))):=by rw [Finset.mul_sum]
    _≤_:=by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      -- The actual sign-magnitude length is nonnegative; use all-real
      -- nonnegative extension only to apply the finite subset lemma.
      have h:=actualLiftedRosterSum R D z label hinj (fun x=>(1+max 0 x)^k*Real.exp (-2*mu*max 0 x)) (fun _=>by positivity)
      have hn (w:Fin 4→Bool×Fin (R+1)):0≤liftMagnitude w:=Finset.sum_nonneg (fun _ _=>by positivity)
      have hz(p:P):0≤∑i,(((z p).val i).natAbs:ℝ):=displacementSize_nonneg _
      simpa only [max_eq_right (hz _), max_eq_right (hn _),displacementSize] using h

end
end XuGap.ActualFreeCellMomentFamily851
#print axioms XuGap.ActualFreeCellMomentFamily851.actualFreeCellPointMoment
#print axioms XuGap.ActualFreeCellMomentFamily851.actualFreeCellMomentFamily
