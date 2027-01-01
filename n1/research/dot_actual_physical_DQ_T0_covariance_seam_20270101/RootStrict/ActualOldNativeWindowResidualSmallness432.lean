import OriginalActualResolventExponential851

/-! Original selected physical window residual reserve: for positive
physical exponent and any fixed finite Gram/inverse cap, the literal
exp(-σ r/25) cost eventually fits the original 1/(2M) positivity
budget. No volume enters this scalar choice. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualResolventExponential851
theorem actualOldNativeWindowResidualEventuallySmall432
    (M ρ γ B K:ℝ)(hM:0<M)(hρ:0<ρ)(hγ:0<γ)(hB:0≤B):
    ∃r0:ℝ,200≤r0 ∧ ∀r:ℝ,r0≤r→
      K*(Real.exp (-(min (ρ/2) (γ/4))*(r/25))*(B*K))≤1/(2*M):=by
  let σ:=min (ρ/2) (γ/4)
  have hσ:0<σ:=lt_min (by positivity) (by positivity)
  let C:=B*K^2
  have hC:0≤C:=by dsimp [C];positivity
  let U:=1+2*M*C
  have hU:0<U:=by dsimp [U];positivity
  let r0:=max 200 ((25/σ)*Real.log U)
  refine ⟨r0,le_max_left _ _,?_⟩
  intro r hr
  have hh:(25/σ)*Real.log U≤r:=(le_max_right _ _).trans hr
  have hlog:Real.log U≤σ*(r/25):=by
    have hs:0<25/σ:=div_pos (by norm_num) hσ
    have h1:Real.log U≤r/(25/σ):=(le_div_iff₀ hs).2 (by simpa [mul_comm] using hh)
    convert h1 using 1
    field_simp
  have he:Real.exp (-σ*(r/25))≤U⁻¹:=by
    calc
      Real.exp (-σ*(r/25))≤Real.exp (-Real.log U):=Real.exp_le_exp.mpr (by nlinarith [hlog])
      _=U⁻¹:=by rw [Real.exp_neg,Real.exp_log hU]
  have hCdiv:C/U≤1/(2*M):=by
    have h2:0<2*M:=by positivity
    apply (div_le_div_iff₀ hU h2).2
    dsimp [U]
    nlinarith
  calc
    K*(Real.exp (-(min (ρ/2) (γ/4))*(r/25))*(B*K))=C*Real.exp (-σ*(r/25)):=by dsimp [σ,C];ring
    _≤ C*U⁻¹:=mul_le_mul_of_nonneg_left he hC
    _= C/U:=by rw [div_eq_mul_inv]
    _≤1/(2*M):=hCdiv
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeWindowResidualEventuallySmall432
