import ActualOldNativeRatioCoupledCoverReserve432
/-! Original same physical used Gaussian trace-moment smallness from
true rare linear and exact mandatory half defect rates. Constants fixed
before period/r, same β strip comparison scale s and own C bound Kc. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeRatioGaussianHitRareReserve432(B K S a Cβ σ Kc Cs:ℝ)(p:ℕ)
    (hB:0≤B)(hK:0≤K)(hS:0≤S)(ha:0≤a)(hC:0≤Cβ)(hσ:0<σ)(hKc:0≤Kc)(hCs:0≤Cs):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→∀ℓ s:ℝ,0≤ℓ→ℓ≤Real.exp (-σ*r/100)→0≤s→s≤Cs→
      let δ:=Real.sqrt (B*(K*(Real.exp (-σ*(r/25))*(B*K))))*S
      δ≤1/4∧ℓ+6*δ*Real.sqrt (Cβ/2)*a≤1∧
      4*(p:ℝ)*(ℓ+6*δ*Real.sqrt (Cβ/2)*a)*(s*Kc)≤1:=by
  let D:=B*K*S
  let C:=1+6*D*Real.sqrt (Cβ/2)*a
  let R:=4*(p:ℝ)*C*Cs*Kc
  have hD:0≤D:=by unfold D;positivity
  have hC0:0≤C:=by unfold C;positivity
  have hR:0≤R:=by unfold R;positivity
  let M:=4*D+C+R+1
  have hM:0<M:=by unfold M;linarith
  let r0:=max 200 ((100/σ)*Real.log M)
  refine ⟨r0,le_max_left _ _,?_⟩
  intro r hr ℓ s hℓ hℓb hs hsb δ
  have hr0:0≤r:=(by norm_num : 0≤(200:ℝ)).trans ((le_max_left _ _).trans hr)
  have hh:(100/σ)*Real.log M≤r:=(le_max_right _ _).trans hr
  have hlog:Real.log M≤σ*r/100:=by
    have hx:=mul_le_mul_of_nonneg_right hh hσ.le
    rw [show (100/σ)*Real.log M*σ=100*Real.log M by field_simp [hσ.ne']] at hx
    linarith
  have hExp:Real.exp (-σ*r/100)≤M⁻¹:=by
    rw [←Real.exp_log hM,←Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hδ:0≤δ:=by unfold δ;positivity
  have hδb:δ≤D*Real.exp (-σ*r/100):=by
    unfold δ
    rw [actualOldNativeRatioHalfScalarExact432 B K S σ r hB hK]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hσ.le hr0])) hD
  have hsum:ℓ+6*δ*Real.sqrt (Cβ/2)*a≤C*Real.exp (-σ*r/100):=by
    calc
      _≤Real.exp (-σ*r/100)+6*(D*Real.exp (-σ*r/100))*Real.sqrt (Cβ/2)*a:=by gcongr
      _=_:=by unfold C;ring
  have hδsmall:δ≤1/4:=by
    refine hδb.trans ((mul_le_mul_of_nonneg_left hExp hD).trans ?_)
    apply (div_le_iff₀ hM).2
    unfold M
    linarith
  have hsmall:ℓ+6*δ*Real.sqrt (Cβ/2)*a≤1:=by
    refine hsum.trans ((mul_le_mul_of_nonneg_left hExp hC0).trans ?_)
    apply (div_le_iff₀ hM).2
    unfold M
    linarith
  have hhit:4*(p:ℝ)*(ℓ+6*δ*Real.sqrt (Cβ/2)*a)*(s*Kc)≤R*Real.exp (-σ*r/100):=by
    calc
      _≤4*(p:ℝ)*(C*Real.exp (-σ*r/100))*(Cs*Kc):=by gcongr
      _=_:=by unfold R;ring
  refine ⟨hδsmall,hsmall,hhit.trans ((mul_le_mul_of_nonneg_left hExp hR).trans ?_)⟩
  apply (div_le_iff₀ hM).2
  unfold M
  linarith
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioGaussianHitRareReserve432
