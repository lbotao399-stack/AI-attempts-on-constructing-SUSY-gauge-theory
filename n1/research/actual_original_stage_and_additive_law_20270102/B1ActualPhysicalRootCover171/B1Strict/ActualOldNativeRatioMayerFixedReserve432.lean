import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Choose a genuine fixed half-chain reserve before periods and r,
then a small linear-price threshold. Inputs are true fixed-stage
constants, not coupling or lattice-size dependent selections. -/
namespace Step17Source.Occupied.Marked
noncomputable section
theorem actualOldNativeRatioMayerFixedReserve432(C a S K:ℝ)(hC:0≤C)(ha:0≤a)(hS:0<S)(hK:0<K)(p:ℕ):
    ∃τ ℓ0:ℝ,0<τ∧τ≤1/4∧0<ℓ0∧∀ℓ s:ℝ,0≤ℓ→ℓ≤ℓ0→0≤s→s≤S→
      ℓ+6*τ*Real.sqrt (C/2)*a≤1∧4*(p:ℝ)*(ℓ+6*τ*Real.sqrt (C/2)*a)*(s*K)≤1:=by
  let T:=min (1:ℝ) (1/(1+4*(p:ℝ)*S*K))
  let B:=6*Real.sqrt (C/2)*a
  let τ:=min (1/4:ℝ) (T/(2*(1+B)))
  let ℓ0:=T/2
  have hT:0<T:=by dsimp [T]; positivity
  have hB:0≤B:=by dsimp [B];positivity
  have hτ:0<τ:=by dsimp [τ];positivity
  refine ⟨τ,ℓ0,hτ,min_le_left _ _,by dsimp [ℓ0];positivity,?_⟩
  intro ℓ s hℓ hℓ0 hs hsl
  have hτT:τ*(2*(1+B))≤T:=
    (le_div_iff₀ (show 0<2*(1+B) by positivity)).1 (min_le_right _ _)
  have h0:ℓ+6*τ*Real.sqrt (C/2)*a≤T:=by
    dsimp [ℓ0] at hℓ0
    rw [show 6*τ*Real.sqrt (C/2)*a=τ*B by dsimp [B];ring]
    nlinarith [hτT,hτ.le]
  refine ⟨h0.trans (min_le_left _ _),?_⟩
  have ht:=h0.trans (min_le_right _ _)
  have hT2:(1+4*(p:ℝ)*S*K)>0:=by positivity
  have hm:=(le_div_iff₀ hT2).1 ht
  have hsc:4*(p:ℝ)*(ℓ+6*τ*Real.sqrt (C/2)*a)*(s*K)≤4*(p:ℝ)*(ℓ+6*τ*Real.sqrt (C/2)*a)*(S*K):=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsl hK.le) (by positivity)
  exact hsc.trans (by nlinarith [hm])
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRatioMayerFixedReserve432
