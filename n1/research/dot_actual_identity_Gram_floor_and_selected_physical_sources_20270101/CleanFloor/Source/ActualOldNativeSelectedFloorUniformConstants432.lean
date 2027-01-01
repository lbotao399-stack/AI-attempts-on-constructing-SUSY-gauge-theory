import ActualOldNativeUniformFlatConstantRebound432
import ActualOldNativePhysicalLocalPatchOverlapRebound432

/-! Explicit lower floor and allowable curved-row tolerance determined
before the physical period and original row roster. These are the exact
numerical absorption inequalities in the original physical flat patch
estimate, with the actual row/column and overlap cardinal bounds. -/
namespace Step17Source.Occupied.Marked
noncomputable section

def actualOldNativeUniformFloorLambda432 (L B:ℕ)(cd κ:ℝ):ℝ :=
  (1+4*actualOldNativeUniformFlatConstant432 B cd κ*
    (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ))⁻¹

def actualOldNativeUniformFloorDelta432 (L B:ℕ)(cd κ:ℝ):ℝ :=
  (1+2*(2*actualOldNativeUniformFlatConstant432 B cd κ*
    (3*(actualOldNativeUniformRowCap432 B):ℕ)*(actualOldNativeUniformColCap432 B:ℝ)*
    (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ)))⁻¹

theorem actualOldNativeSelectedFloorUniformConstants432
    (L B:ℕ)(cd κ:ℝ)(hcd:0<cd)(hκ:0<κ):
    let lam:=actualOldNativeUniformFloorLambda432 L B cd κ
    let δ:=actualOldNativeUniformFloorDelta432 L B cd κ
    0<lam ∧ lam≤1 ∧ 0<δ ∧ δ≤1 ∧
    2*lam*(2*actualOldNativeUniformFlatConstant432 B cd κ)*
      (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ)≤1 ∧
    (2*actualOldNativeUniformFlatConstant432 B cd κ*
      (3*(actualOldNativeUniformRowCap432 B):ℕ)*(actualOldNativeUniformColCap432 B:ℝ)*δ^2)*
      (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ)≤1/2:=by
  let C:=actualOldNativeUniformFlatConstant432 B cd κ
  let K:ℝ:=4*C*(actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ)
  let M:ℝ:=2*C*(3*(actualOldNativeUniformRowCap432 B):ℕ)*(actualOldNativeUniformColCap432 B:ℝ)*
    (actualOldNativeLocalOverlapCap432 L (actualOldNativeUniformOverlapRadius432 L B):ℝ)
  have hC:0<C:=actualOldNativeUniformFlatConstantPos432 B cd κ hcd hκ
  have hK:0≤K:=by dsimp [K];positivity
  have hM:0≤M:=by dsimp [M];positivity
  have ha:0<1+K:=by linarith
  have hb:0<1+2*M:=by linarith
  have hLam: (1+K)⁻¹≤1:=by rw [inv_eq_one_div];exact (div_le_iff₀ ha).mpr (by linarith)
  have hDel: (1+2*M)⁻¹≤1:=by rw [inv_eq_one_div];exact (div_le_iff₀ hb).mpr (by linarith)
  have hDelPos:0<(1+2*M)⁻¹:=inv_pos.mpr hb
  refine ⟨inv_pos.mpr ha,hLam,hDelPos,hDel,?_,?_⟩
  · change 2*(1+K)⁻¹*(2*C)*_≤1
    have h:(1+K)⁻¹*K≤1:=by
      rw [inv_eq_one_div,div_mul_eq_mul_div,one_mul]
      exact (div_le_iff₀ ha).mpr (by linarith)
    convert h using 1 <;> dsimp [K] <;> ring
  · change (2*C*_*_*((1+2*M)⁻¹)^2)*_≤1/2
    have h:M*(1+2*M)⁻¹≤1/2:=by
      rw [inv_eq_one_div,mul_one_div]
      exact (div_le_iff₀ hb).mpr (by linarith)
    have hpow:((1+2*M)⁻¹)^2≤(1+2*M)⁻¹:=by nlinarith [mul_nonneg hDelPos.le (sub_nonneg.mpr hDel)]
    have hh: M*((1+2*M)⁻¹)^2≤1/2:=(mul_le_mul_of_nonneg_left hpow hM).trans h
    convert hh using 1 <;> dsimp [M] <;> ring
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFloorUniformConstants432
