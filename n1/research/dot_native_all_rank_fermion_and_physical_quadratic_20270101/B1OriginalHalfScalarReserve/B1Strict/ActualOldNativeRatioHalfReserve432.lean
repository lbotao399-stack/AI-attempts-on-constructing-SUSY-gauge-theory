import ActualOldNativeRatioHalfWeightPhysical432
import ActualOldNativeWindowResidualSmallness432
/-! Scalar reserve at the same original fixed stage, ensuring true half
weights are summable at radius r. Choose larger M only for the scalar
smallness inequality; the physical spectral M0 does not change. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
theorem actualOldNativeRatioHalfReserve432
    (M0 ρ γ B K S:ℝ)(hM:0<M0)(hρ:0<ρ)(hγ:0<γ)(hB:0≤B)(hK:0≤K)(hS:0≤S):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
      let σ:=min (ρ/2) (γ/4)
      let ε:=Real.exp (-σ*(r/25))*(B*K)
      K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*S≤1/2:=by
  let M1:=M0+2*B*S^2
  have hM1:0<M1:=by dsimp [M1];positivity
  have hM01:M0≤M1:=le_add_of_nonneg_right (by positivity)
  obtain ⟨r0,hr0,hr⟩:=actualOldNativeWindowResidualEventuallySmall432 M1 ρ γ B K hM1 hρ hγ hB
  refine ⟨r0,hr0,?_⟩
  intro r h
  dsimp only
  let σ:=min (ρ/2) (γ/4)
  let ε:=Real.exp (-σ*(r/25))*(B*K)
  have hε:0≤ε:=by dsimp [ε];positivity
  have hh:K*ε≤1/(2*M1):=hr r h
  constructor
  · exact hh.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  · have hs:B*(K*ε)*S^2≤1/4:=by
      have hmult:K*ε*(2*M1)≤1:=(le_div_iff₀ (by positivity:0<2*M1)).mp hh
      have hnon:0≤2*M0*(K*ε):=by positivity
      dsimp [M1] at hmult
      nlinarith only [hmult,hnon]
    have hsq:(Real.sqrt (B*(K*ε))*S)^2≤(1/2:ℝ)^2:=by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      norm_num
      exact hs
    exact (sq_le_sq₀ (by positivity) (by norm_num : 0≤(1/2:ℝ))).mp hsq
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioHalfReserve432
