import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Original Lemma10.3 unaffected and Corollary10.4 annular losses
paid from their actual scalar Taylor path bounds and true owner row
counts. The three primary delayed scale relations appear explicitly,
not an independently supposed aggregate loss inequality. -/
namespace XuGap.ActualOwnerDelayedTaylorAbsorption851
noncomputable section

theorem actualUnaffectedDelayedReserve
    (t tc r T tail cdc V E Bdef V0 E0 D0 Ccount c:ℝ)(N n:ℕ)
    (ht:0≤t)(htc:0≤tc)(hr:0≤r)(hT:0≤T)(htail:0≤tail)(hcdc:0≤cdc)
    (hV:0≤V)(hE:0≤E)(hD:0≤Bdef)(hV0:0≤V0)(hE0:0≤E0)(hD0:0≤D0)
    (_hCount0:0≤Ccount)(hTc:tc≤2*t)
    (hVcap:V≤V0*t)(hEcap:E≤E0*(r^2*T^2+tail))(hDcap:Bdef≤D0*(r*T+tail))
    (hCount:(n:ℝ)≤Ccount*r^4*(N:ℝ))
    (hQuartic:2*cdc*Ccount*r^4*t^2≤c/12)
    (hMismatch:6*V0*E0*Ccount*r^4*(r^2*T^2+tail)≤(c/12)*t)
    (hDefect:3*V0^2*D0*Ccount*r^4*(r*T+tail)≤c/12):
    (cdc*tc^4/8+6*V*E+3*V^2*Bdef)*(n:ℝ)≤(c/4)*t^2*(N:ℝ):=by
  have hQ:cdc*tc^4/8≤2*cdc*t^4:=by
    nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ htc hTc 4) hcdc]
  have hM:6*V*E≤6*V0*t*E0*(r^2*T^2+tail):=by
    have h:=mul_le_mul hVcap hEcap hE (mul_nonneg hV0 ht)
    nlinarith only [h]
  have hD':3*V^2*Bdef≤3*(V0*t)^2*D0*(r*T+tail):=by
    have h:=mul_le_mul (pow_le_pow_left₀ hV hVcap 2) hDcap hD (sq_nonneg (V0*t))
    nlinarith only [h]
  have htotal:0≤2*cdc*t^4+6*V0*t*E0*(r^2*T^2+tail)+3*(V0*t)^2*D0*(r*T+tail):=by positivity
  calc
    _≤(2*cdc*t^4+6*V0*t*E0*(r^2*T^2+tail)+3*(V0*t)^2*D0*(r*T+tail))*(n:ℝ):=
      mul_le_mul_of_nonneg_right (by linarith only [hQ,hM,hD']) (Nat.cast_nonneg _)
    _≤(2*cdc*t^4+6*V0*t*E0*(r^2*T^2+tail)+3*(V0*t)^2*D0*(r*T+tail))*(Ccount*r^4*(N:ℝ)):=
      mul_le_mul_of_nonneg_left hCount htotal
    _≤_:=by
      have hq:=mul_le_mul_of_nonneg_right hQuartic (show 0≤t^2*(N:ℝ) by positivity)
      have hm:=mul_le_mul_of_nonneg_right hMismatch (show 0≤t*(N:ℝ) by positivity)
      have hd:=mul_le_mul_of_nonneg_right hDefect (show 0≤t^2*(N:ℝ) by positivity)
      nlinarith only [hq,hm,hd]

theorem actualAnnularDelayedReserve
    (A E V Dm Dg cdc tc t r A0 E0 V0 M0 G0 tail Ccount c:ℝ)
    (N nf nb nc:ℕ)
    (_hA:0≤A)(hE:0≤E)(hV:0≤V)(hDm:0≤Dm)(hDg:0≤Dg)(hcdc:0≤cdc)
    (ht:0≤t)(htc:0≤tc)(hr:0≤r)(htail:0≤tail)(hA0:0≤A0)(hE0:0≤E0)
    (hV0:0≤V0)(hM0:0≤M0)(hG0:0≤G0)(hCount0:0≤Ccount)
    (hA':A≤A0*t)(hE':E≤E0*(r^2*t^2+tail))(hV':V≤V0*t)
    (hM':Dm≤M0*(r^2*t^2+tail))(hG':Dg≤G0*(r*t+tail))(hTc:tc≤2*t)
    (hCountF:(nf:ℝ)≤Ccount*r^4*(N:ℝ))
    (hCountB:(nb:ℝ)≤Ccount*r^4*(N:ℝ))
    (hCountC:(nc:ℝ)≤Ccount*r^4*(N:ℝ))
    (hAffine:9*A0*E0*Ccount*r^4*(r^2*t^2+tail)≤(c/16)*t)
    (hQuartic:2*cdc*Ccount*r^4*t^2≤c/16)
    (hMismatch:6*V0*M0*Ccount*r^4*(r^2*t^2+tail)≤(c/16)*t)
    (hDefect:3*V0^2*G0*Ccount*r^4*(r*t+tail)≤c/16):
    6*A*E*(nf:ℝ)+3*A*E*(nb:ℝ)+
      (cdc*tc^4/8+6*V*Dm+3*V^2*Dg)*(nc:ℝ)≤(c/4)*t^2*(N:ℝ):=by
  have hAE:A*E≤A0*t*E0*(r^2*t^2+tail):=by
    have h:=mul_le_mul hA' hE' hE (mul_nonneg hA0 ht)
    nlinarith only [h]
  have hAEpos:0≤A0*t*E0*(r^2*t^2+tail):=by positivity
  have hf:6*A*E*(nf:ℝ)≤6*(A0*t*E0*(r^2*t^2+tail))*(Ccount*r^4*(N:ℝ)):=by
    have h:=mul_le_mul hAE hCountF (Nat.cast_nonneg nf) hAEpos
    nlinarith only [h]
  have hb:3*A*E*(nb:ℝ)≤3*(A0*t*E0*(r^2*t^2+tail))*(Ccount*r^4*(N:ℝ)):=by
    have h:=mul_le_mul hAE hCountB (Nat.cast_nonneg nb) hAEpos
    nlinarith only [h]
  have hcoarse:=actualUnaffectedDelayedReserve t tc r t tail cdc V Dm Dg V0 M0 G0 Ccount (3*c/4) N nc
    ht htc hr ht htail hcdc hV hDm hDg hV0 hM0 hG0 hCount0 hTc hV' hM' hG' hCountC
    (by linarith only [hQuartic]) (by linarith only [hMismatch]) (by linarith only [hDefect])
  have hh:=mul_le_mul_of_nonneg_right hAffine (show 0≤t*(N:ℝ) by positivity)
  nlinarith only [hf,hb,hcoarse,hh]

end
end XuGap.ActualOwnerDelayedTaylorAbsorption851
#print axioms XuGap.ActualOwnerDelayedTaylorAbsorption851.actualUnaffectedDelayedReserve
#print axioms XuGap.ActualOwnerDelayedTaylorAbsorption851.actualAnnularDelayedReserve
