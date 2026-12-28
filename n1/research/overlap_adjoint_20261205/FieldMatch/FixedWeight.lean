import FixedScalar

/-! # The reflected vacuum of a polynomially weighted operator -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H} {Ω : H}
    {R : ℝ → ℝ → H →L[ℂ] H} {Q : ℝ → Set (H →L[ℂ] H)}
    {C A p c δ B N : ℝ} {m b n : ℕ}

def fixedSymbol (n : ℕ) (s : ℝ) (p : FourMomentum) : ℂ :=
  ↑(Real.exp (-s * max p.1 0) * (1+max p.1 0)^n)

theorem fixed_symbol_bound {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (n : ℕ) (p : FourMomentum) :
    ‖fixedSymbol n s p‖ ≤ Real.exp 1 * n.factorial / s^n := by
  have h := le_max_right p.1 0
  have sp := hs.1
  have a := Real.pow_div_factorial_le_exp (s*(1+max p.1 0)) (by positivity) n
  rw [div_le_iff₀ (by positivity : 0 < (n.factorial : ℝ)),mul_pow] at a
  rw [fixedSymbol,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤
    Real.exp (-s * max p.1 0) * (1+max p.1 0)^n),le_div_iff₀ (by positivity : 0 < s^n),
    mul_assoc,mul_comm _ (s^n)]
  refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add,show -s * max p.1 0 + s*(1+max p.1 0) = s by ring]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hs.2) (by positivity)

theorem fixed_symbol {s : ℝ} (hs : s ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    BoundedSymbol (fixedSymbol n s) :=
  ⟨by unfold fixedSymbol; fun_prop,_,fixed_symbol_bound hs n⟩

omit [CompleteSpace H] in
theorem fixed_weight_recover (S : JointSpectrum H) {s : ℝ}
    (hs : s ∈ Ioc (0:ℝ) 1) (n : ℕ) :
    S.read (fixedSymbol n s) * heatDamp S n = S.read (euclidean_wave (s,0)) := by
  rw [heatDamp,← S.mul (fixed_symbol hs n) (heat_weight_symbol _)]
  apply congrArg S.read
  funext p
  have h := le_max_right p.1 0
  have b : (1+max p.1 0)^n ≠ 0 := by positivity
  rw [fixedSymbol,heatWeight,← Complex.ofReal_mul,mul_assoc,mul_inv_cancel₀ b,mul_one]
  simp [euclidean_wave,translationWave,timePhase,abs_of_pos hs.1]

omit [CompleteSpace H] in
theorem fixed_weight_ground (hg : S.cut 0 Ω = Ω) (n : ℕ) :
    heatDamp S n Ω = Ω := by
  have h : heatDamp S n * S.cut 0 = S.cut 0 := by
    rw [heatDamp,JointSpectrum.cut,← S.mul (heat_weight_symbol _) (energySymbol_bounded _)]
    apply congrArg S.read
    funext p
    by_cases k : p.1 ≤ 0
    · simp [energySymbol,k,heatWeight,max_eq_right k]
    simp [energySymbol,k]
  have e := congrArg (fun T : H →L[ℂ] H => T Ω) h
  simpa only [ContinuousLinearMap.mul_apply,hg] using e

#print axioms XuGap.EnergyUnits.fixed_symbol_bound
#print axioms XuGap.EnergyUnits.fixed_symbol
#print axioms XuGap.EnergyUnits.fixed_weight_recover
#print axioms XuGap.EnergyUnits.fixed_weight_ground

end EnergyUnits
end XuGap
