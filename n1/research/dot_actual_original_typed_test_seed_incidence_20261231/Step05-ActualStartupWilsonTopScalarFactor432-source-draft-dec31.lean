import ActualHardTwoPositiveRowsSymbol432
import Mathlib.Tactic

/-! Original top ell scalar factor (16.1) for the literal actual
hard-fine initial represented row constants. φ has a removable
value at zero by rationalization. Matrix/contour/path registration
separate, no native analytic bound claimed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo

def actualStartupTopRootScalar432 (c:ActualHardRowConstants)(s:ℝ):ℝ:=
  Real.sqrt ((1+c.σfine*s)⁻¹-c.cdfine)

def actualStartupTopCL432 (c:ActualHardRowConstants):ℝ:=
  Real.sqrt (1-c.cdfine)

def actualStartupTopPhi432 (c:ActualHardRowConstants)(s:ℝ):ℝ:=
  -c.σfine/((1+c.σfine*s)*
    (actualStartupTopRootScalar432 c s+actualStartupTopCL432 c))

theorem actualStartupTopPhi_factor432 (c:ActualHardRowConstants)(s:ℝ)
    (hs:0≤s)(hσ:0≤c.σfine)(hcd:c.cdfine<1)
    (hpos:0≤(1+c.σfine*s)⁻¹-c.cdfine):
    actualStartupTopRootScalar432 c s=
      actualStartupTopCL432 c+s*actualStartupTopPhi432 c s:=by
  let A:=actualStartupTopRootScalar432 c s
  let B:=actualStartupTopCL432 c
  let t:=1+c.σfine*s
  have ht:0<t:=by dsimp [t];positivity
  have hA:0≤A:=Real.sqrt_nonneg _
  have hB:0<B:=Real.sqrt_pos.2 (by linarith)
  have hsum:0<A+B:=by linarith
  have hA2:A^2=t⁻¹-c.cdfine:=Real.sq_sqrt hpos
  have hB2:B^2=1-c.cdfine:=Real.sq_sqrt (by linarith)
  have hdiff:(A-B)*(A+B)=t⁻¹-1:=by nlinarith only [hA2,hB2]
  have hlin:(A-B)*(t*(A+B))= -c.σfine*s:=by
    calc
      _=t*((A-B)*(A+B)):=by ring
      _=t*(t⁻¹-1):=by rw [hdiff]
      _= -c.σfine*s:=by
        rw [mul_sub,mul_inv_cancel₀ (ne_of_gt ht),mul_one]
        dsimp [t]
        ring
  change A=B+s*(-c.σfine/(t*(A+B)))
  have hden:t*(A+B)≠0:=ne_of_gt (mul_pos ht hsum)
  have hh:A-B=(-c.σfine*s)/(t*(A+B)):=(eq_div_iff hden).2 hlin
  calc
    A=B+((-c.σfine*s)/(t*(A+B))):=by linarith only [hh]
    _=B+s*(-c.σfine/(t*(A+B))):=by ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualStartupTopPhi_factor432
