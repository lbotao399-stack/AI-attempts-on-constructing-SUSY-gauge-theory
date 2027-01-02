import ActualOldOrdinaryWilsonComplexConeKernel432
import ActualOldOrdinaryVariableSpinPrincipalSplit432
/-! Principal original Wilson denominator is nonzero on a genuine
complex cone *away from the origin*. Scaling p by accumulated M
preserves the cone and only shrinks the imaginary bound. This is
used on the seam, never to invert the principal pole at p=0. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Complex
open scoped BigOperators
set_option maxHeartbeats 1500000

theorem actualOldOrdinaryPrincipalDComplexConeNonzero432(steps:List ActualOrdinaryHistoryStep)(p:HistMomentum)
    (hx:∀i,|(p i).re|≤3*Real.pi/2)
    (hX:0<actualOldOrdinaryWilsonL1Real432 (fun i=>(p i).re))
    (hY:actualOldOrdinaryWilsonL1Real432 (fun i=>(p i).im)≤1)
    (hcone:actualOldOrdinaryWilsonL1Real432 (fun i=>(p i).im)≤
      actualOldOrdinaryWilsonConeκ432*actualOldOrdinaryWilsonL1Real432 (fun i=>(p i).re)):
    actualOldOrdinarySpinPrincipalDLiteral432 steps p≠0:=by
  let M:=actualOldOrdinarySpinWidthLiteral432 steps
  have hM:0<M:=actualOldOrdinarySpinWidthPos432 steps
  have hMr:0<(M:ℝ):=by exact_mod_cast hM
  have hM1:1≤(M:ℝ):=by exact_mod_cast hM
  have hMc:(M:ℂ)≠0:=by exact_mod_cast hM.ne'
  let x:=fun j:Fin 4=>(p j).re
  let y:=fun j:Fin 4=>(p j).im
  let xx:=fun j:Fin 4=>x j/(M:ℝ)
  let yy:=fun j:Fin 4=>y j/(M:ℝ)
  have hXX:actualOldOrdinaryWilsonL1Real432 xx=actualOldOrdinaryWilsonL1Real432 x/(M:ℝ):=by
    unfold actualOldOrdinaryWilsonL1Real432 xx
    simp_rw [abs_div,abs_of_pos hMr]
    rw [←Finset.sum_div] <;> rfl
  have hYY:actualOldOrdinaryWilsonL1Real432 yy=actualOldOrdinaryWilsonL1Real432 y/(M:ℝ):=by
    unfold actualOldOrdinaryWilsonL1Real432 yy
    simp_rw [abs_div,abs_of_pos hMr]
    rw [←Finset.sum_div] <;> rfl
  have hxx:∀j,|xx j|≤3*Real.pi/2:=by
    intro j
    unfold xx
    rw [abs_div,abs_of_pos hMr]
    exact (div_le_div_of_nonneg_right (hx j) hMr.le).trans ((div_le_iff₀ hMr).mpr
      (by nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hM1)]))
  have hyy:actualOldOrdinaryWilsonL1Real432 yy≤1:=by
    rw [hYY]
    exact (div_le_iff₀ hMr).mpr (by linarith)
  have hco:actualOldOrdinaryWilsonL1Real432 yy≤actualOldOrdinaryWilsonConeκ432*actualOldOrdinaryWilsonL1Real432 xx:=by
    rw [hXX,hYY,←mul_div_assoc]
    exact div_le_div_of_nonneg_right hcone hMr.le
  have hcq:(fun j=>(xx j:ℂ)+(yy j:ℂ)*Complex.I)=histScale M p:=by
    funext j
    unfold xx yy x y histScale
    push_cast
    calc
      _=(((p j).re:ℂ)+((p j).im:ℂ)*Complex.I)/(M:ℂ):=by ring
      _=_:=by rw [Complex.re_add_im]
  have hl:=actualOldOrdinaryWilsonComplexConeLower432 xx yy hxx (by rw [hXX];positivity) hyy hco
  rw [hcq] at hl
  have hc:0<actualOldOrdinaryWilsonConeC432:=by unfold actualOldOrdinaryWilsonConeC432;positivity
  have hx':0<actualOldOrdinaryWilsonL1Real432 xx:=by rw [hXX];positivity
  have hbare:actualOldOrdinaryBandOmegaLiteral432 (histScale M p)+actualOldOrdinaryBandKLiteral432 (histScale M p)≠0:=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hl)
  exact mul_ne_zero (pow_ne_zero _ hMc) hbare
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryPrincipalDComplexConeNonzero432
