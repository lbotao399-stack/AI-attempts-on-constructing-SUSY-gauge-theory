import ActualOldNativePrincipalLineComplexLower432
import ActualOldRegisterPositiveRowsUnified432

/-! Exact literal principal f2 inverse cap with the actual
complex thin-strip line denominator, no scalar inverse at
a nonprincipal zero of the filter. -/
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix
noncomputable section

def actualOldNativePrincipalLineHalf432:ℝ:=actualHistPrincipalLineLowerConst432/2

def actualOldNativePrincipalBoxLower432(w:ℝ):ℝ:=
  (Real.exp (-w)*actualOldNativePrincipalLineHalf432)^4

theorem actualOldNativePrincipalLineHalfPositive432:
    0<actualOldNativePrincipalLineHalf432:=by unfold actualOldNativePrincipalLineHalf432 actualHistPrincipalLineLowerConst432;positivity

theorem actualOldNativePrincipalBoxLowerPositive432(w:ℝ):
    0<actualOldNativePrincipalBoxLower432 w:=by unfold actualOldNativePrincipalBoxLower432; exact pow_pos (mul_pos (Real.exp_pos _) actualOldNativePrincipalLineHalfPositive432) _

theorem actualOldNativePrincipalBoxComplexLower432(L:ℕ)(hL:0<L)
    (p:HistMomentum)(w:ℝ)(hw:0≤w)(hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w):
    actualOldNativePrincipalBoxLower432 w≤‖histBox L (histScale L p)‖:=by
  have hLp:0<(L:ℝ):=by exact_mod_cast hL
  let a:=actualOldNativePrincipalLineHalf432
  have ha:0<a:=actualOldNativePrincipalLineHalfPositive432
  have h1:∀i,Real.exp (-w)*a≤‖actualHistBoxCoord432 L (histScale L p i)‖:=by
    intro i
    rw [actualHistBoxCoordLine432,norm_div,norm_mul,Complex.norm_natCast]
    have hphase:Real.exp (-w)≤‖Complex.exp (-Complex.I*(((L-1)/2:ℕ):ℂ)*histScale L p i)‖:=by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      simp [Complex.mul_re,Complex.mul_im,histScale,Complex.div_natCast_re,Complex.div_natCast_im]
      have hc:((((L-1)/2:ℕ):ℝ))≤(L:ℝ):=by exact_mod_cast (show (L-1)/2≤L by omega)
      have hm:0≤((((L-1)/2:ℕ):ℝ)):=by positivity
      have hlow:-(w:ℝ)≤(p i).im:=(abs_le.mp (hy i)).1
      rw [←mul_div_assoc]
      apply (le_div_iff₀ hLp).mpr
      nlinarith [mul_le_mul_of_nonneg_left hlow hm,mul_le_mul_of_nonneg_left hc hw]
    have hline:=actualOldNativePrincipalLineComplexLower432 L hL p i w hw hw1 hw0 (hx i) (hy i)
    change a*(L:ℝ)≤‖histLine L (histScale L p) i‖ at hline
    apply (le_div_iff₀ hLp).mpr
    have hm:=mul_le_mul hphase hline (by positivity:0≤a*(L:ℝ)) (norm_nonneg _)
    exact hm.trans' (by ring_nf;exact le_rfl)
  unfold actualOldNativePrincipalBoxLower432
  change (Real.exp (-w)*a)^4≤‖∏i:Fin 4,actualHistBoxCoord432 L (histScale L p i)‖
  rw [norm_prod]
  have hprod: (Real.exp (-w)*a)^4=∏i:Fin 4,Real.exp (-w)*a:=by simp
  rw [hprod]
  exact Finset.prod_le_prod (fun _ _=>by positivity) (fun i _=>h1 i)

theorem actualOldNativePrincipalF2InvBound432(step:ActualOrdinaryHistoryStep)
    (p:HistMomentum)(w:ℝ)(hw:0≤w)(hw1:w≤1)(hw0:4*w≤actualHistPrincipalLineLowerConst432)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)(hy:∀i,|(p i).im|≤w)(i j:HistTwo):
    ‖histF2InvDiag step (histScale step.L p) i j‖≤
      (actualOldNativePrincipalBoxLower432 w^step.J*actualOldNativePrincipalLineHalf432^2)⁻¹/(step.L:ℝ)^2:=by
  have hL:0<(step.L:ℝ):=by exact_mod_cast step.hL
  let a:=actualOldNativePrincipalLineHalf432
  let B:=actualOldNativePrincipalBoxLower432 w
  have ha:0<a:=actualOldNativePrincipalLineHalfPositive432
  have hB:0<B:=actualOldNativePrincipalBoxLowerPositive432 w
  have hb:=actualOldNativePrincipalBoxComplexLower432 step.L step.hL p w hw hw1 hw0 hx hy
  unfold histF2InvDiag
  rw [Matrix.diagonal_apply]
  split
  · rename_i hij
    subst i
    unfold histF2Entry histLocalBoxPower
    rw [norm_inv,norm_mul,norm_pow,norm_prod]
    have hline: (a*(step.L:ℝ))^2≤∏i∈j.val,‖histLine step.L (histScale step.L p) i‖:=by
      have h:=Finset.prod_le_prod (s:=j.val) (fun _ _=>by positivity :∀i∈j.val,0≤a*(step.L:ℝ))
        (fun i _=>actualOldNativePrincipalLineComplexLower432 step.L step.hL p i w hw hw1 hw0 (hx i) (hy i))
      simpa [j.property] using h
    have hprod:B^step.J*(a*(step.L:ℝ))^2≤
      ‖histBox step.L (histScale step.L p)‖^step.J*∏i∈j.val,‖histLine step.L (histScale step.L p) i‖:=
      mul_le_mul (pow_le_pow_left₀ hB.le hb _) hline (by positivity) (by positivity)
    have hpos:0<B^step.J*(a*(step.L:ℝ))^2:=by positivity
    have hinv: (‖histBox step.L (histScale step.L p)‖^step.J*∏i∈j.val,‖histLine step.L (histScale step.L p) i‖)⁻¹≤
      (B^step.J*(a*(step.L:ℝ))^2)⁻¹:=(inv_le_inv₀ (hpos.trans_le hprod) hpos).mpr hprod
    exact hinv.trans_eq (by unfold B a;ring)
  · rw [norm_zero]
    positivity

end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePrincipalBoxComplexLower432
#print axioms Step17Source.Occupied.HardTwo.actualOldNativePrincipalF2InvBound432
