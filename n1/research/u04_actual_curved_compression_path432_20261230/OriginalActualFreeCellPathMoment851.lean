import OriginalActualLiftedDisplacementRoster851
import Mathlib.Tactic

/-! Original Curvature(2) complete lifted cell path price. Actual symbol
Fourier coefficient has smaller-strip exponential decay; actual route
length and multiplicity include native internal slots and coordinate
orders. Exponential weight of the actual complete route is paid before
any endpoint grouping, giving the true L^12 and L^18 moments. -/
namespace XuGap.ActualFreeCellPathMoment851
open ActualLiftedDisplacementRoster851 ActualLiftedFourierMoment851
open scoped BigOperators
noncomputable section
variable {P:Type}[Fintype P]

def displacementSize {R:ℕ}(z:LiftDisplacement R):ℝ:=∑i,((z.val i).natAbs:ℝ)

theorem displacementSize_nonneg {R:ℕ}(z:LiftDisplacement R):0≤displacementSize z:=Finset.sum_nonneg (fun _ _=>by positivity)

/-- Original Fourier-strip moment source, actual physical length cap
l0=C L and actual weighted coefficient exp(a0 len). -/
theorem actualFreeCellMomentTwo (R D:ℕ)(z:P→LiftDisplacement R)(label:P→Fin D)
    (hinj:Function.Injective (fun p:P=>(z p,label p)))(coef:P→ℂ)(len:P→ℝ)
    (mu a0 l0 B:ℝ)(hmu:0<mu)(hmu1:mu≤1)(ha0:0≤a0)(_hl0:0≤l0)(hB:0≤B)
    (hlen:∀p,0≤len p ∧ len p≤l0*(1+displacementSize (z p)))
    (hdec:∀p,‖coef p‖≤B*Real.exp (-3*mu*displacementSize (z p)))
    (hreserve:a0*l0≤mu):
    (∑p,‖coef p‖*(len p)^2*Real.exp (a0*len p))≤
      B*l0^2*Real.exp mu*((D:ℝ)*((2*Real.exp 1/mu^2)*(4/mu)^4)):=by
  have hpoint (p:P):‖coef p‖*(len p)^2*Real.exp (a0*len p)≤
      B*l0^2*Real.exp mu*((1+displacementSize (z p))^2*Real.exp (-2*mu*displacementSize (z p))):=by
    let s:=displacementSize (z p)
    have hs:0≤s:=displacementSize_nonneg _
    have hs1:0≤1+s:=by linarith
    have hpow:len p^2≤l0^2*(1+s)^2:=by
      have h:=pow_le_pow_left₀ (hlen p).1 (hlen p).2 2
      simpa only [mul_pow] using h
    have hw:a0*len p≤mu*(1+s):= (mul_le_mul_of_nonneg_left (hlen p).2 ha0).trans
      (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hreserve hs1)
    have hm:=mul_le_mul (hdec p) hpow (sq_nonneg _) (by positivity : 0≤B*Real.exp (-3*mu*s))
    have h2:=mul_le_mul hm (Real.exp_le_exp.mpr hw) (Real.exp_pos _).le (by positivity : 0≤B*Real.exp (-3*mu*s)*(l0^2*(1+s)^2))
    have he:Real.exp (-3*mu*s)*Real.exp (mu*(1+s))=Real.exp mu*Real.exp (-2*mu*s):=by
      rw [←Real.exp_add,←Real.exp_add]
      congr 1
      ring
    calc
      _≤B*Real.exp (-3*mu*s)*(l0^2*(1+s)^2)*Real.exp (mu*(1+s)):=h2
      _=B*l0^2*(1+s)^2*(Real.exp (-3*mu*s)*Real.exp (mu*(1+s))):=by ring
      _=_:=by rw [he]; ring
  calc
    _≤∑p,B*l0^2*Real.exp mu*((1+displacementSize (z p))^2*Real.exp (-2*mu*displacementSize (z p))):=Finset.sum_le_sum (fun p _=>hpoint p)
    _=B*l0^2*Real.exp mu*(∑p,(1+displacementSize (z p))^2*Real.exp (-2*mu*displacementSize (z p))):=by rw [Finset.mul_sum]
    _≤_:=mul_le_mul_of_nonneg_left (actualLiftedPathMoment R D z label hinj mu hmu hmu1) (by positivity)

end
end XuGap.ActualFreeCellPathMoment851
#print axioms XuGap.ActualFreeCellPathMoment851.actualFreeCellMomentTwo
