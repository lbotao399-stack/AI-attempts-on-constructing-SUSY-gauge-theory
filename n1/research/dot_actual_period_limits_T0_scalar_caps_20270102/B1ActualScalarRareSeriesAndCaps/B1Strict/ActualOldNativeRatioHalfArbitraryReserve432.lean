import ActualOldNativeRatioHalfReserve432
/-! Fixed before-period scalar reserve for arbitrary requested
half-weight contraction τ>0. This can pay the original finite cover
and occurrence polynomial separately without altering physical M0. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeRatioHalfArbitraryReserve432
    (M0 ρ γ B K S τ:ℝ)(hM:0<M0)(hρ:0<ρ)(hγ:0<γ)(hB:0≤B)(hK:0≤K)(hS:0≤S)(hτ:0<τ):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→
      let σ:=min (ρ/2) (γ/4)
      let ε:=Real.exp (-σ*(r/25))*(B*K)
      K*ε≤1/(2*M0)∧Real.sqrt (B*(K*ε))*S≤τ:=by
  let M1:=M0+B*S^2/(2*τ^2)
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
  · have hmult:K*ε*(2*M1)≤1:=(le_div_iff₀ (by positivity:0<2*M1)).mp hh
    have hmul:=mul_le_mul_of_nonneg_right hmult (sq_nonneg τ)
    have he:K*ε*(2*M1)*τ^2=2*M0*(K*ε)*τ^2+B*(K*ε)*S^2:=by
      dsimp [M1]
      field_simp [hτ.ne'] <;> ring
    rw [he,one_mul] at hmul
    have hnon:0≤2*M0*(K*ε)*τ^2:=by positivity
    have hs:B*(K*ε)*S^2≤τ^2:=by linarith
    have hsq:(Real.sqrt (B*(K*ε))*S)^2≤τ^2:=by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      exact hs
    exact (sq_le_sq₀ (by positivity) hτ.le).mp hsq
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioHalfArbitraryReserve432
