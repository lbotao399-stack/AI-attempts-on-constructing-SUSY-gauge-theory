import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-! Spin Gaussian §3 actual distinct-coordinate tail charge.
One common real comparison Gaussian measure and its exact
exponential moment are the source. Only distinct physical
representatives indexed by ι count; repeated events must be
grouped upstream. No extra independence assumption. -/
namespace XuGap
open MeasureTheory Set
open scoped ENNReal BigOperators
set_option maxHeartbeats 1000000

theorem originalDistinctTail944 {Ω ι:Type} [MeasurableSpace Ω] [Fintype ι]
    (μ:Measure Ω) (Z:ι→Ω→ℝ) (hZ:∀ i,Measurable (Z i))
    {a T C:ℝ} (ha:0≤a) (hT:0≤T)
    (hm:(∫⁻ w,ENNReal.ofReal (Real.exp (a*(∑ i,(Z i w)^2))) ∂μ)
      ≤ENNReal.ofReal (Real.exp (C*(Fintype.card ι:ℝ)))) :
    μ {w | ∀ i,T≤|Z i w|}
      ≤ENNReal.ofReal (Real.exp ((C-a*T^2)*(Fintype.card ι:ℝ))) := by
  classical
  let f:Ω→ℝ≥0∞ := fun w=>ENNReal.ofReal (Real.exp (a*(∑ i,(Z i w)^2)))
  let t:ℝ:=a*(T^2*(Fintype.card ι:ℝ))
  have hf:Measurable f:=by
    dsimp [f]
    fun_prop
  have hsubset:{w | ∀ i,T≤|Z i w|}⊆{w|ENNReal.ofReal (Real.exp t)≤f w}:=by
    intro w hw
    have hstep:∀ i,T^2≤(Z i w)^2 := by
      intro i
      have hh:=hw i
      rw [←sq_abs (Z i w)]
      exact pow_le_pow_left₀ hT hh 2
    have hsum: (T^2*(Fintype.card ι:ℝ))≤∑ i,(Z i w)^2:=by
      calc
        _=∑ _i:ι,T^2:=by simp [mul_comm]
        _≤_:=Finset.sum_le_sum fun i _=>hstep i
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum ha))
  refine (measure_mono hsubset).trans ?_
  have hmark:=meas_ge_le_lintegral_div (μ:=μ) hf.aemeasurable
    (ε:=ENNReal.ofReal (Real.exp t)) (by simp [Real.exp_pos]) (by simp)
  refine hmark.trans ?_
  refine (ENNReal.div_le_div_right hm _).trans_eq ?_
  rw [←ENNReal.ofReal_div_of_pos (Real.exp_pos t),←Real.exp_sub]
  congr 2
  dsimp [t]
  ring

#print axioms originalDistinctTail944
end XuGap
