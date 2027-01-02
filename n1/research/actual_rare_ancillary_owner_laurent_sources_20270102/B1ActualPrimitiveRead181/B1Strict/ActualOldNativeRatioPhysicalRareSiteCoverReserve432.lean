import ActualOldNativeRatioCoupledCoverReserve432
import ActualOldNativeRatioCoverPolynomialReserve432
/-! True physical read-ball rooted cover price: exact inverse hit
12L^4(2b+1)^4, and one cover unit each literal read vertex. Both
original linear rare rate and mandatory half-residual rare rate retain
an exponential spare after this actual polynomial root count. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeRatioPhysicalRareSiteCoverReserve432(L:ℕ)(B K S a Cβ σ α Cb:ℝ)
    (hB:0≤B)(hK:0≤K)(hS:0≤S)(ha:0≤a)(hC:0≤Cβ)(hσ:0<σ)(hα:0≤α)(hCb:0≤Cb):
    ∃r0:ℝ,200≤r0∧∀r:ℝ,r0≤r→∀b:ℕ,(b:ℝ)≤Cb*(1+r)→∀ℓ:ℝ,0≤ℓ→ℓ≤Real.exp (-σ*r/100)→
      let δ:=Real.sqrt (B*(K*(Real.exp (-σ*(r/25))*(B*K))))*S
      δ*Real.exp α≤1/4 ∧
      (((2*b+1)^4*(12*L^4):ℕ):ℝ)*(ℓ*Real.exp α+6*δ*Real.sqrt (Cβ/2)*a*Real.exp (3*α))≤Real.exp (-σ*r/200):=by
  let C0:=12*(L:ℝ)^4*(2*Cb+1)^4
  let C1:=Real.exp α+6*B*K*S*Real.sqrt (Cβ/2)*a*Real.exp (3*α)
  have hC0:0≤C0:=by unfold C0;positivity
  have hC1:0≤C1:=by unfold C1;positivity
  obtain ⟨r₁,hr₁,hsmall⟩:=actualOldNativeRatioCoupledCoverReserve432 B K (2*S) σ α 1 0 hB hK (by positivity) hσ hα (by simp;positivity)
  obtain ⟨r₂,hprice⟩:=actualOldNativeRatioCoverPolynomialReserve432 (σ/100) (C0*C1) (by positivity) (by positivity)
  refine ⟨max r₁ r₂,hr₁.trans (le_max_left _ _),?_⟩
  intro r hr b hb ℓ hℓ hℓb δ
  have hrpos:0≤r:=(by norm_num:0≤(200:ℝ)).trans (hr₁.trans ((le_max_left _ _).trans hr))
  have h0:=hsmall r ((le_max_left _ _).trans hr)
  have hδsmall:δ*Real.exp α≤1/4:=by
    have he:Real.sqrt (B*(K*(Real.exp (-σ*(r/25))*(B*K))))*(2*S)*Real.exp (α*(1+0*r))=2*(δ*Real.exp α):=by dsimp [δ];ring_nf
    rw [he] at h0
    linarith
  have hδ:0≤δ:=by unfold δ;positivity
  have hδb:δ≤B*K*S*Real.exp (-σ*r/100):=by
    unfold δ
    rw [actualOldNativeRatioHalfScalarExact432 B K S σ r hB hK]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_nonneg hσ.le hrpos])) (by positivity)
  have hcount:(((2*b+1)^4*(12*L^4):ℕ):ℝ)≤C0*(1+r)^4:=by
    push_cast
    have hh:(2*(b:ℝ)+1)≤(2*Cb+1)*(1+r):=by nlinarith only [hb,hrpos]
    have hpow:=pow_le_pow_left₀ (by positivity:0≤2*(b:ℝ)+1) hh 4
    calc
      _≤((2*Cb+1)*(1+r))^4*(12*(L:ℝ)^4):=mul_le_mul_of_nonneg_right hpow (by positivity)
      _=_:=by dsimp [C0];ring
  have hinner:ℓ*Real.exp α+6*δ*Real.sqrt (Cβ/2)*a*Real.exp (3*α)≤C1*Real.exp (-σ*r/100):=by
    calc
      _≤Real.exp (-σ*r/100)*Real.exp α+6*(B*K*S*Real.exp (-σ*r/100))*Real.sqrt (Cβ/2)*a*Real.exp (3*α):=by gcongr
      _=_:=by dsimp [C1];ring
  refine ⟨hδsmall,?_⟩
  calc
    _≤(C0*(1+r)^4)*(C1*Real.exp (-σ*r/100)):=mul_le_mul hcount hinner (by positivity) (by positivity)
    _=(C0*C1)*(r+1)^4*Real.exp (-(σ/100)*r):=by
      rw [show -σ*r/100=-(σ/100)*r by ring]
      ring
    _≤_:=by simpa only [show -(σ/100/2)*r = -σ*r/200 by ring] using hprice r ((le_max_right _ _).trans hr)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioPhysicalRareSiteCoverReserve432
