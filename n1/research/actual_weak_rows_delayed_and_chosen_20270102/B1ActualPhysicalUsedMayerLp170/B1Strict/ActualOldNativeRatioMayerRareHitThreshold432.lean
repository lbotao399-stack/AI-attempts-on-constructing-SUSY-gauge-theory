import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic
/-! Fixed-stage threshold for the actual rare endpoint reserve.
Genuine root budgets decaying exp(-c r) pay b≤1 and 4p hit sK≤1
with threshold before periods and coupling. No actual schedule
identification assumed. -/
namespace Step17Source.Occupied.Marked
open Filter
open scoped Topology
noncomputable section
theorem actualOldNativeRatioMayerRareHitThreshold432(c L0 δ0 a C S K:ℝ)
    (hc:0<c)(hL0:0≤L0)(hδ0:0≤δ0)(ha:0≤a)(hC:0≤C)(hS:0<S)(hK:0<K)(p:ℕ):
    ∃r0:ℝ,∀r:ℝ,r0≤r→∀ℓ δ s:ℝ,
      0≤ℓ→ℓ≤L0*Real.exp (-c*r)→0≤δ→δ≤δ0*Real.exp (-c*r)→0≤s→s≤S→
      δ≤1/4 ∧ ℓ+6*δ*Real.sqrt (C/2)*a≤1 ∧
      4*(p:ℝ)*(ℓ+6*δ*Real.sqrt (C/2)*a)*(s*K)≤1:=by
  let H:=L0+6*δ0*Real.sqrt (C/2)*a
  let T:=min (1/4:ℝ) (1/(1+4*(p:ℝ)*S*K))
  have hT:0<T:=by dsimp [T]; positivity
  have hH:0≤H:=by dsimp [H];positivity
  have hlim:Tendsto (fun r:ℝ=>(H+δ0)*Real.exp (-c*r)) atTop (𝓝 0):=by
    have he:Tendsto (fun r:ℝ=>-c*r) atTop atBot:=by
      simpa [Function.comp_def,neg_mul] using tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    have ht:=Real.tendsto_exp_atBot.comp he
    simpa [Function.comp_def] using ht.const_mul (H+δ0)
  have hev:∀ᶠr:ℝ in atTop,(H+δ0)*Real.exp (-c*r)<T:=hlim.eventually (gt_mem_nhds hT)
  obtain ⟨r0,hr0⟩:=eventually_atTop.1 hev
  refine ⟨r0,?_⟩
  intro r hr ℓ δ s hℓ hℓcap hδ hδcap hs hscap
  have hrare:ℓ+6*δ*Real.sqrt (C/2)*a≤H*Real.exp (-c*r):=by
    dsimp [H]
    nlinarith [mul_le_mul_of_nonneg_right hδcap (show 0≤6*Real.sqrt (C/2)*a by positivity)]
  have he:=hr0 r hr
  have hrareT:ℓ+6*δ*Real.sqrt (C/2)*a≤T:=hrare.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hδ0) (Real.exp_nonneg _)).trans he.le)
  have hδT:δ≤T:=hδcap.trans ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hH) (Real.exp_nonneg _)).trans he.le)
  refine ⟨hδT.trans (min_le_left _ _),hrareT.trans ((min_le_left _ _).trans (by norm_num)),?_⟩
  have ht:=hrareT.trans (min_le_right _ _)
  have hT2:(1+4*(p:ℝ)*S*K)>0:=by positivity
  have hm:= (le_div_iff₀ hT2).1 ht
  have h0:0≤ℓ+6*δ*Real.sqrt (C/2)*a:=by positivity
  have hsc:4*(p:ℝ)*(ℓ+6*δ*Real.sqrt (C/2)*a)*(s*K)≤4*(p:ℝ)*(ℓ+6*δ*Real.sqrt (C/2)*a)*(S*K):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hscap hK.le) (by positivity)
  exact hsc.trans (by nlinarith [hm])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMayerRareHitThreshold432
