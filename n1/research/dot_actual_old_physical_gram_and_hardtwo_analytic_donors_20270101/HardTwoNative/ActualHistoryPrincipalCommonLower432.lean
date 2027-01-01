import ActualHistoryAliasBoxDecay432
import ActualHistoryPrincipalExtraRosterLower432

/-! Actual real principal common line and box lower using the
literal q-chain and real sinc-equivalent sine inequality.
Includes harmonic zero exactly, then one uniform Cauchy shrink. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators

def actualHistPrincipalLineLowerConst432:ℝ:=2/(3*Real.pi)

theorem actualHistPrincipalLineRealLower432 (P:ℕ)(hP:0<P)
    (p:HistMomentum)(i:Fin 4)(hr:(p i).im=0)(hx:|(p i).re|≤3*Real.pi/2):
    actualHistPrincipalLineLowerConst432≤
      ‖histLine P (histScale P p) i‖/(P:ℝ):=by
  have hPr:0<(P:ℝ):=by exact_mod_cast hP
  have hp:(p i)=((p i).re:ℂ):=by apply Complex.ext <;> simp [hr]
  by_cases h0:(p i).re=0
  · have hp0:p i=0:=by rw [hp,h0]; simp
    have hline:histLine P (histScale P p) i=(P:ℂ):=by simp [histLine,histScale,hp0]
    rw [hline,Complex.norm_natCast,div_self hPr.ne']
    unfold actualHistPrincipalLineLowerConst432
    apply (div_le_iff₀ (by positivity : 0<3*Real.pi)).mpr
    linarith [Real.pi_gt_three]
  · have hqLow:=actualHistQScaleLower432 p i hx 0 (by simp [hr])
    simp only [neg_zero,zero_div,Real.exp_zero,mul_one] at hqLow
    have hchain:=congrArg norm (actualHistLineQChain432 P hP p i)
    rw [norm_mul] at hchain
    have hqUp:‖histQ (histScale P p) i‖≤|(p i).re|/(P:ℝ):=by
      unfold histQ histScale
      rw [hp,←Complex.ofReal_natCast,←Complex.ofReal_div]
      simpa [abs_div,abs_of_pos hPr,Real.norm_eq_abs] using
        (Real.norm_exp_I_mul_ofReal_sub_one_le (x:=(p i).re/(P:ℝ)))
    have hm:actualHistPrincipalLineLowerConst432*|(p i).re|≤
        (|(p i).re|/(P:ℝ))*‖histLine P (histScale P p) i‖:=
      hqLow.trans (hchain.symm.le.trans (mul_le_mul_of_nonneg_right hqUp (norm_nonneg _)))
    have hpos : 0 < |(p i).re| :=abs_pos.mpr h0
    apply (le_div_iff₀ hPr).mpr
    apply (le_of_mul_le_mul_right _ hpos)
    have hm':(actualHistPrincipalLineLowerConst432*|(p i).re|)*(P:ℝ)≤
        |(p i).re| *‖histLine P (histScale P p) i‖:=
      (le_div_iff₀ hPr).mp (by
        calc
          _≤_:=hm
          _=_:=by ring)
    nlinarith

theorem actualHistPrincipalCommonBoxCoordLower432 (P:ℕ)(hP:0<P)
    (p:HistMomentum)(i:Fin 4)(hr:(p i).im=0)(hx:|(p i).re|≤3*Real.pi/2):
    actualHistPrincipalLineLowerConst432≤
      ‖actualHistBoxCoord432 P (histScale P p i)‖:=by
  rw [actualHistBoxCoordLine432,norm_div,norm_mul,Complex.norm_natCast]
  have hphase:‖Complex.exp (-Complex.I*(((P-1)/2:ℕ):ℂ)*histScale P p i)‖=1:=by
    rw [Complex.norm_exp]
    simp [Complex.mul_re,Complex.mul_im,histScale,Complex.div_natCast_im,hr]
  rw [hphase,one_mul]
  exact actualHistPrincipalLineRealLower432 P hP p i hr hx

theorem actualHistPrincipalCommonBoxLower432 (P:ℕ)(hP:0<P)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    actualHistPrincipalLineLowerConst432^4≤‖histBox P (histScale P p)‖:=by
  change _≤‖∏i:Fin 4,actualHistBoxCoord432 P (histScale P p i)‖
  rw [norm_prod]
  have hf:actualHistPrincipalLineLowerConst432^4=
      ∏i:Fin 4,actualHistPrincipalLineLowerConst432:=by simp
  rw [hf]
  apply Finset.prod_le_prod
  · intro i _; unfold actualHistPrincipalLineLowerConst432; positivity
  · intro i _; exact actualHistPrincipalCommonBoxCoordLower432 P hP p i (hr i) (hx i)

/-- Actual cumulative box B has a real lower depending only on
the current coarsest J, not on finer history length. -/
theorem actualHistPrincipalCumulativeBoxLower432 (r:ActualHistBoxRoster432)
    (hR:ActualHistBoxRosterWidths432 r)(hM:actualHistBoxRosterRatioMass432 r≤1)
    (p:HistMomentum)(hr:∀i,(p i).im=0)(hx:∀i,|(p i).re|≤3*Real.pi/2):
    (actualHistPrincipalLineLowerConst432^4)^r.J*Real.exp (-36)≤
      ‖r.value (histScale r.width p)‖:=by
  change _≤‖histBox r.width (histScale r.width p)^r.J*
    r.extraValue (histScale r.width p)‖
  rw [norm_mul,norm_pow]
  apply mul_le_mul
  · exact pow_le_pow_left₀ (by unfold actualHistPrincipalLineLowerConst432; positivity)
      (actualHistPrincipalCommonBoxLower432 r.width hR.1 p hr hx) r.J
  · exact actualHistPrincipalExtraRosterLower432 r hR hM p hr hx
  · positivity
  · positivity

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistPrincipalCumulativeBoxLower432
