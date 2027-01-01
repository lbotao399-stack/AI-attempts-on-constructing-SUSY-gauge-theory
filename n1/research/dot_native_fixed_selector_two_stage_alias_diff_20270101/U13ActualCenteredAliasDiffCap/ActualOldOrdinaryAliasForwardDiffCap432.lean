import ActualHistoryAliasBoxDecay432
import Mathlib.Analysis.Complex.Exponential
/-! Actual centered ordinary history alias, true fine forward phase
multiplier has one L^{-1} factor with the literal shifted alias
offset. Startup Parseval is separate; no principal pole estimate. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem actualOldAliasNormByOffset432 (L:ℕ)(hL:0<L)(p:HistMomentum)(l:HistAlias L)(i:Fin 4)
    (η:ℝ)(hη:0≤η)(hx:|(p i).re|≤3*Real.pi/2)(hy:|(p i).im|≤η):
    ‖histAliasMomentum L p l i‖≤
      ((3*Real.pi/2+η+2*Real.pi)*(1+|actualHistAliasRealOffset432 L l i|))/(L:ℝ):=by
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  let a:=actualHistAliasRealOffset432 L l i
  have hre:|(histAliasMomentum L p l i).re|≤(3*Real.pi/2+2*Real.pi*|a|)/(L:ℝ):=by
    rw [actualHistAliasRe432,abs_div,abs_of_pos hLr]
    apply div_le_div_of_nonneg_right _ hLr.le
    calc
      _≤|(p i).re|+|2*Real.pi*a|:=abs_add_le _ _
      _≤_:=by rw [abs_mul,abs_of_nonneg (by positivity:0≤2*Real.pi)];exact add_le_add_left hx _
  have him:|(histAliasMomentum L p l i).im|≤η/(L:ℝ):=by
    rw [actualHistAliasImag432 L hL p l i,abs_div,abs_of_pos hLr]
    exact div_le_div_of_nonneg_right hy hLr.le
  calc
    _≤|(histAliasMomentum L p l i).re|+|(histAliasMomentum L p l i).im|:=Complex.norm_le_abs_re_add_abs_im _
    _≤(3*Real.pi/2+2*Real.pi*|a|)/(L:ℝ)+η/(L:ℝ):=add_le_add hre him
    _≤_:=by
      rw [←add_div]
      apply div_le_div_of_nonneg_right _ hLr.le
      nlinarith [abs_nonneg a,Real.pi_pos,mul_nonneg hη (abs_nonneg a),mul_nonneg Real.pi_pos.le (abs_nonneg a)]

theorem actualOldOrdinaryAliasForwardDiffCap432 (L:ℕ)(hL:0<L)(p:HistMomentum)(l:HistAlias L)(i:Fin 4)
    (η:ℝ)(hη:0≤η)(hx:|(p i).re|≤3*Real.pi/2)(hy:|(p i).im|≤η):
    ‖histQ (histAliasMomentum L p l) i‖≤
      ((2+Real.exp η)*(3*Real.pi/2+η+2*Real.pi)*(1+|actualHistAliasRealOffset432 L l i|))/(L:ℝ):=by
  let q:=histAliasMomentum L p l i
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hq:=actualOldAliasNormByOffset432 L hL p l i η hη hx hy
  have him:|q.im|≤η:=by
    dsimp [q];rw [actualHistAliasImag432 L hL p l i,abs_div,abs_of_pos hLr]
    have hL1:1≤(L:ℝ):=by exact_mod_cast hL
    exact (div_le_div_of_nonneg_right hy hLr.le).trans ((div_le_iff₀ hLr).2 (by nlinarith [mul_nonneg hη (sub_nonneg.mpr hL1)]))
  have hmul:‖Complex.exp (Complex.I*q)-1‖≤(2+Real.exp η)*‖q‖:=by
    by_cases hh:‖q‖≤1
    · have hp:‖Complex.I*q‖≤1:=by simpa [norm_mul] using hh
      calc
        _≤2*‖Complex.I*q‖:=Complex.norm_exp_sub_one_le hp
        _≤_:=by rw [norm_mul,Complex.norm_I,one_mul];nlinarith [mul_nonneg (Real.exp_pos η).le (norm_nonneg q)]
    · have hE:‖Complex.exp (Complex.I*q)‖≤Real.exp η:=by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        simpa [Complex.mul_re] using (neg_le_abs q.im).trans him
      calc
        _≤‖Complex.exp (Complex.I*q)‖+‖(1:ℂ)‖:=norm_sub_le _ _
        _≤Real.exp η+1:=by simpa using add_le_add_right hE (1:ℝ)
        _≤_:=by nlinarith [Real.exp_pos η,mul_nonneg (Real.exp_pos η).le (sub_nonneg.mpr (le_of_not_ge hh))]
  change ‖Complex.exp (Complex.I*q)-1‖≤_
  apply hmul.trans
  calc
    _≤(2+Real.exp η)*((3*Real.pi/2+η+2*Real.pi)*(1+|actualHistAliasRealOffset432 L l i|)/(L:ℝ)):=
      mul_le_mul_of_nonneg_left hq (by positivity)
    _=_:=by ring
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualOldAliasNormByOffset432
#print axioms Step17Source.Occupied.HardTwo.actualOldOrdinaryAliasForwardDiffCap432
