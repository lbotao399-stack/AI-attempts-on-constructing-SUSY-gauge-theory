import ActualOldNativeBandErrorEntryEnvelope432
import ActualOldNativeBandLiftLength432
namespace Step17Source.Occupied.Marked
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators
noncomputable section
def actualOldNativeBandFourierMoment432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (stride:ℕ)(a:ℝ)(s t:Fin 4)(p:ActualOldNativeBandPath432):ℝ:=
  ‖F p.1 s t‖*(1+(actualOldNativeBandRoute432 p).length)^2*
    Real.exp (2*a*stride*(actualOldNativeBandRoute432 p).length)

theorem actualOldNativeBandErrorEnvelopeFactor432(F:LiftVector→Fin 4→Fin 4→ℂ)
    (K:ℝ)(stride:ℕ)(a:ℝ)(s t:Fin 4)(p:ActualOldNativeTwoBandPaths432×Fin 4)
    (hK:0<K)(ha:0≤a):
    actualOldNativeBandErrorEnvelope432 F 1 K stride a s t p≤
      (2*K/(24:ℝ)^2)*actualOldNativeBandFourierMoment432 F stride a s p.2 p.1.1*
        actualOldNativeBandFourierMoment432 F stride a p.2 t p.1.2:=by
  let x:ℝ:=(actualOldNativeBandRoute432 p.1.1).length
  let y:ℝ:=(actualOldNativeBandRoute432 p.1.2).length
  let d:ℝ:=(actualOldNativeBandJoinedRoute432 p.1).length
  let e:ℝ:=(actualOldNativeBandComparisonRoute432 p.1).length
  have hx:0≤x:=by dsimp [x];positivity
  have hy:0≤y:=by dsimp [y];positivity
  have hd:d=x+y:=by simp [d,x,y,actualOldNativeBandJoinedRoute432,List.length_append]
  have he:e≤d:=by dsimp [e,d];exact_mod_cast actualOldNativeBandComparisonLength432 p.1
  have hp0:1+d≤(1+x)*(1+y):=by rw [hd];nlinarith [mul_nonneg hx hy]
  have hp:(1+d)^2≤(1+x)^2*(1+y)^2:=by
    have h0:0≤1+d:=by rw [hd];linarith
    calc
      _ ≤ ((1+x)*(1+y))^2 := pow_le_pow_left₀ h0 hp0 _
      _ = _:=by ring
  have hE:Real.exp (a*stride*(d+e))≤Real.exp (2*a*stride*x)*Real.exp (2*a*stride*y):=by
    rw [←Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h0:a*(stride:ℝ)≥0:=mul_nonneg ha (by positivity)
    have hh:=mul_le_mul_of_nonneg_left he h0
    rw [hd] at hh
    nlinarith
  let f:=‖F p.1.1.1 s p.2‖
  let g:=‖F p.1.2.1 p.2 t‖
  let b:=2*K/(24:ℝ)^2*f*g
  have hb:0≤b:=by dsimp [b,f,g];positivity
  have h1:0≤(1+d)^2:=sq_nonneg _
  have h2:0≤Real.exp (2*a*stride*x)*Real.exp (2*a*stride*y):=by positivity
  unfold actualOldNativeBandErrorEnvelope432 actualOldNativeBandFourierMoment432
  change f*g/(24:ℝ)^2*(2*(K*1*(1+d)^2))*Real.exp (a*stride*(d+e))≤
    (2*K/(24:ℝ)^2)*(f*(1+x)^2*Real.exp (2*a*stride*x))*(g*(1+y)^2*Real.exp (2*a*stride*y))
  calc
    _ = b*((1+d)^2*Real.exp (a*stride*(d+e))) := by dsimp [b];ring
    _ ≤ b*(((1+x)^2*(1+y)^2)*(Real.exp (2*a*stride*x)*Real.exp (2*a*stride*y))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hp hE (Real.exp_nonneg _) (by positivity)) hb
    _ = _:=by dsimp [b];ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBandErrorEnvelopeFactor432
