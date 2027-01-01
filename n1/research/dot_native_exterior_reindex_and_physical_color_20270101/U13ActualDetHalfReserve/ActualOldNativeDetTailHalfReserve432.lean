import ActualOldNativeWindowResidualSmallness432
/-! Scalar reserve for determinant ordered window-tail half chain;
the physical M0 stays unchanged. The radius grows at fixed
stage parameters; no uniform varying L/J claim. -/
noncomputable section
namespace Step17Source.Occupied.Marked
theorem actualOldNativeDetTailHalfReserve432
    (M0 ρ γ B KR S:ℝ)(hM:0<M0)(hρ:0<ρ)(hγ:0<γ)(hB:0≤B)(hKR:0≤KR)(hS:0≤S):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
      let σ:=min (ρ/2) (γ/4)
      let KE:=Real.exp (-σ*(r/25))*B*KR
      Real.sqrt (KE/M0)*S≤1/2:=by
  let M1:=1+2*S^2
  have hM1:0<M1:=by dsimp [M1];positivity
  obtain ⟨r0,hr0,hr⟩:=actualOldNativeWindowResidualEventuallySmall432 M1 ρ γ (B*KR/M0) 1 hM1 hρ hγ (by positivity)
  refine ⟨r0,hr0,?_⟩
  intro r h
  dsimp only
  let σ:=min (ρ/2) (γ/4)
  let E:=Real.exp (-σ*(r/25))*B*KR/M0
  have hE:0≤E:=by dsimp [E];positivity
  have hh:E≤1/(2*M1):=by
    have h0:=hr r h
    change (1:ℝ)*(Real.exp (-σ*(r/25))*((B*KR/M0)*1))≤1/(2*M1) at h0
    simpa [E,div_eq_mul_inv,mul_assoc] using h0
  have hsq:E*S^2≤1/4:=by
    have hm:E*(2*M1)≤1:=(le_div_iff₀ (by positivity :0<2*M1)).mp hh
    dsimp [M1] at hm
    nlinarith only [hm,hE]
  have hh2:(Real.sqrt E*S)^2≤(1/2:ℝ)^2:=by
    rw [mul_pow,Real.sq_sqrt hE]
    norm_num
    exact hsq
  nlinarith only [hh2,show 0≤Real.sqrt E*S by positivity]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailHalfReserve432
