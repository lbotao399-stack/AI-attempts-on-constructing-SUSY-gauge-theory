import ActualNativeWeightedShortLongBudget432
namespace Step17Source.Occupied.Marked
open scoped ENNReal
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000

/-- A numerical choice from the actual finite common derivative and
strengthened value prices, made before any period. This only supplies
the scalar margins: the original local short-label extension is still
needed at that radius. -/
theorem actualNativeShortLongQuarterChoice432(B C:ℝ≥0∞)(hB:B≠⊤)(hC:C≠⊤)
    (ν:ℝ)(hν:0<ν):
    ∃D ε:ℝ,0<D∧0<ε∧ENNReal.ofReal ε*B+ENNReal.ofReal (Real.exp (-ν*D))*C≤1/4:=by
  let b:=B.toReal
  let c:=C.toReal
  have hb:0≤b:=ENNReal.toReal_nonneg
  have hc:0≤c:=ENNReal.toReal_nonneg
  let ε:ℝ:=1/(8*(b+1))
  let D:ℝ:=8*(c+1)/ν
  have hε:0<ε:=by dsimp [ε];positivity
  have hD:0<D:=by dsimp [D];positivity
  have heq:ν*D=8*(c+1):=by dsimp [D];field_simp
  have hεb:ε*b≤1/8:=by
    dsimp [ε]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0<8*(b+1))).2
    linarith
  have hExp:1+ν*D≤Real.exp (ν*D):=by linarith [Real.add_one_le_exp (ν*D)]
  have hDpos:0<Real.exp (ν*D):=Real.exp_pos _
  have hct:c/Real.exp (ν*D)≤1/8:=by
    apply (div_le_iff₀ hDpos).2
    rw [heq] at hExp ⊢
    linarith
  have hcTail:Real.exp (-ν*D)*c≤1/8:=by
    rw [show -ν*D=-(ν*D) by ring,Real.exp_neg,inv_mul_eq_div]
    simpa [mul_comm] using hct
  refine ⟨D,ε,hD,hε,?_⟩
  rw [←ENNReal.ofReal_toReal hB,←ENNReal.ofReal_toReal hC,
      ←ENNReal.ofReal_mul hε.le,←ENNReal.ofReal_mul (Real.exp_pos _).le,
      ←ENNReal.ofReal_add (mul_nonneg hε.le hb) (mul_nonneg (Real.exp_pos _).le hc)]
  have hsum:ε*b+Real.exp (-ν*D)*c≤1/4:=by linarith
  have he:ENNReal.ofReal (1/4:ℝ)=(1/4:ℝ≥0∞):=by rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ)<4)];norm_num
  rw [←he]
  exact ENNReal.ofReal_le_ofReal hsum
#print axioms actualNativeShortLongQuarterChoice432
end
end Step17Source.Occupied.Marked
