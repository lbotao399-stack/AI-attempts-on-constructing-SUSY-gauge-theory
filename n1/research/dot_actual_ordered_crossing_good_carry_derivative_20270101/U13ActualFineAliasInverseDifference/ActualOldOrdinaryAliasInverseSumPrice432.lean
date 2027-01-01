import ActualOldOrdinaryAliasForwardDiffCap432
import ActualOldOrdinaryAliasFineCrossingPhase432
import ActualOldOrdinaryAliasWeightMomentMass432
/-! Finite actual inverse-cell alias transform and one true fine forward
difference. Physical Ep/Eh normal-equation alias readback and strip bound
remain premises; this theorem does not fit a new principal symbol. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1200000

def actualOldOrdinaryAliasInverse432 (L:ℕ)(p:HistMomentum)
    (F:HistAlias L→ℂ)(r:HistAlias L):ℂ:=
  (∑l:HistAlias L,actualOldOrdinaryFineAliasPhase432 L p l r*F l)/(L:ℂ)^2

theorem actualOldOrdinaryAliasPhaseCap432(L:ℕ)(hL:0<L)(hodd:L%2=1)
    (p:HistMomentum)(l r:HistAlias L)(η:ℝ)(hη:0≤η)
    (hy:∀i,|(p i).im|≤η):
    ‖actualOldOrdinaryFineAliasPhase432 L p l r‖≤Real.exp (4*η):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hpre:∀i:Fin 4, ‖Complex.exp (Complex.I*(histAliasMomentum L p l i)*
      (actualHistAliasOffset432 L r i:ℂ))‖≤Real.exp η:=by
    intro i
    let c:=actualHistAliasRealOffset432 L r i
    have hc:|c|≤(L:ℝ):=by
      have h:=actualHistAliasOffsetBound432 L hodd r i
      dsimp [c];linarith
    have him:|(histAliasMomentum L p l i).im|≤η/(L:ℝ):=by
      rw [actualHistAliasImag432 L hL p l i,abs_div,abs_of_pos hLr]
      exact div_le_div_of_nonneg_right (hy i) hLr.le
    have hcc:((actualHistAliasOffset432 L r i:ℤ):ℂ)=(c:ℂ):=by
      dsimp [c,actualHistAliasRealOffset432]
    rw [hcc,show Complex.I*histAliasMomentum L p l i*(c:ℂ)=
      Complex.I*(c:ℂ)*histAliasMomentum L p l i by ring]
    apply (actualHistExpLinearCap432 c L _ hc).trans
    apply Real.exp_le_exp.mpr
    calc
      _≤(L:ℝ)*(η/(L:ℝ)):=mul_le_mul_of_nonneg_left him hLr.le
      _=η:=by field_simp
  unfold actualOldOrdinaryFineAliasPhase432
  rw [Finset.mul_sum,Complex.exp_sum,norm_prod]
  calc
    _≤∏i:Fin 4,Real.exp η:=Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>by simpa only [mul_assoc] using hpre i)
    _=Real.exp (4*η):=by simp [←Real.exp_nat_mul]

theorem actualOldOrdinaryAliasInverseDiffExact432(L:ℕ)(hL:0<L)(p:HistMomentum)
    (F:HistAlias L→ℂ)(r:HistAlias L)(μ:Fin 4):
    Complex.exp (Complex.I*p μ*(actualOldOrdinaryFineForwardCarry432 L r μ:ℂ))*
      actualOldOrdinaryAliasInverse432 L p F (actualOldOrdinaryFineForwardResidue432 L hL r μ)-
      actualOldOrdinaryAliasInverse432 L p F r=
        (∑l:HistAlias L,actualOldOrdinaryFineAliasPhase432 L p l r*
          F l*histQ (histAliasMomentum L p l) μ)/(L:ℂ)^2:=by
  unfold actualOldOrdinaryAliasInverse432
  rw [←mul_div_assoc,←sub_div,Finset.mul_sum,←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl;intro l _
  rw [←mul_assoc,actualOldOrdinaryFineAliasCrossingPhase432 L hL p l r μ]
  unfold histQ
  ring

theorem actualOldOrdinaryAliasInversePrice432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:3≤j)
    (p:HistMomentum)(F:HistAlias L→ℂ)(r:HistAlias L)(η C:ℝ)
    (hη:0≤η)(hC:0≤C)(hy:∀i,|(p i).im|≤η)
    (hF:∀l,‖F l‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l):
    ‖actualOldOrdinaryAliasInverse432 L p F r‖≤
      (Real.exp (4*η)*C*(∑' z:ℤ,actualHistIntegerWeight432 z)^4)/
        ((L:ℝ)*Real.sqrt L):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hsqrt:0<Real.sqrt (L:ℝ):=Real.sqrt_pos.2 hLr
  unfold actualOldOrdinaryAliasInverse432
  rw [norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  have hs:(∑l:HistAlias L,‖actualOldOrdinaryFineAliasPhase432 L p l r*F l‖)≤
      (Real.exp (4*η)*C*Real.sqrt L)*(∑' z:ℤ,actualHistIntegerWeight432 z)^4:=by
    calc
      _≤∑l:HistAlias L,(Real.exp (4*η)*C*Real.sqrt L)*actualHistAliasWeight432 L j l:=by
        apply Finset.sum_le_sum;intro l _
        rw [norm_mul]
        have h:=mul_le_mul (actualOldOrdinaryAliasPhaseCap432 L hL hodd p l r η hη hy)
          (hF l) (norm_nonneg _) (by positivity)
        convert h using 1 <;> ring
      _≤_:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (actualOldAliasWeightAbsMass432 L j (by omega)) (by positivity)
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  apply le_of_eq
  field_simp [hLr.ne',hsqrt.ne']
  rw [Real.sq_sqrt hLr.le] <;> ring

theorem actualOldOrdinaryAliasInverseDiffPrice432(L j:ℕ)(hL:0<L)(hodd:L%2=1)(hj:3≤j)
    (p:HistMomentum)(F:HistAlias L→ℂ)(r:HistAlias L)(μ:Fin 4)(η C:ℝ)
    (hη:0≤η)(hC:0≤C)(hy:∀i,|(p i).im|≤η)(hx:∀i,|(p i).re|≤3*Real.pi/2)
    (hF:∀l,‖F l‖≤C*Real.sqrt L*actualHistAliasWeight432 L j l):
    ‖Complex.exp (Complex.I*p μ*(actualOldOrdinaryFineForwardCarry432 L r μ:ℂ))*
      actualOldOrdinaryAliasInverse432 L p F (actualOldOrdinaryFineForwardResidue432 L hL r μ)-
      actualOldOrdinaryAliasInverse432 L p F r‖≤
      (Real.exp (4*η)*C*((2+Real.exp η)*(3*Real.pi/2+η+2*Real.pi))*
      (∑' z:ℤ,actualHistIntegerWeight432 z)^4)/((L:ℝ)^2*Real.sqrt L):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hsqrt:0<Real.sqrt (L:ℝ):=Real.sqrt_pos.2 hLr
  let D:ℝ:=(2+Real.exp η)*(3*Real.pi/2+η+2*Real.pi)
  have hD:0≤D:=by dsimp [D];positivity
  rw [actualOldOrdinaryAliasInverseDiffExact432 L hL p F r μ,norm_div,norm_pow,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans
  have hs:∑l:HistAlias L,‖actualOldOrdinaryFineAliasPhase432 L p l r*F l*
      histQ (histAliasMomentum L p l) μ‖≤
      (Real.exp (4*η)*C*Real.sqrt L*D/(L:ℝ))*(∑' z:ℤ,actualHistIntegerWeight432 z)^4:=by
    calc
      _≤∑l:HistAlias L,(Real.exp (4*η)*C*Real.sqrt L*D/(L:ℝ))*
          ((1+|actualHistAliasRealOffset432 L l μ|)*actualHistAliasWeight432 L j l):=by
        apply Finset.sum_le_sum;intro l _
        simp only [norm_mul]
        have h:=mul_le_mul (mul_le_mul (actualOldOrdinaryAliasPhaseCap432 L hL hodd p l r η hη hy)
          (hF l) (norm_nonneg _) (by positivity))
          (actualOldOrdinaryAliasForwardDiffCap432 L hL p l μ η hη (hx μ) (hy μ))
          (norm_nonneg _) (by positivity [actualOldAliasWeightNonneg432 L j l])
        convert h using 1 <;> dsimp [D] <;> ring
      _≤_:=by
        rw [←Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (actualOldAliasWeightAxisMomentMass432 L j hj μ) (by positivity)
  apply (div_le_div_of_nonneg_right hs (by positivity)).trans
  apply le_of_eq
  dsimp [D]
  field_simp [hLr.ne',hsqrt.ne']
  rw [Real.sq_sqrt hLr.le] <;> ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasPhaseCap432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasInverseDiffExact432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasInversePrice432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasInverseDiffPrice432
