import ActualOldNativeSelectedPhysicalFloorFromIdentityRows432

/-! The fine direct-curvature and protected-noise weak tolerances are
chosen from the actual physical floor perturbation budget, before the
physical period and before the local original row roster is selected.
No fitted numerical delta remains in the physical weak-field receiver. -/
namespace Step17Source.Occupied.Marked
noncomputable section

def actualOldNativeSelectedFloorFineTol432(L B:ℕ)(cd κ:ℝ):ℝ:=
  actualOldNativeUniformFloorDelta432 L B cd κ/(1+16*(Real.sqrt (1/384:ℝ)*Real.sqrt cd))

def actualOldNativeSelectedFloorNoiseTol432(L B:ℕ)(cd κ:ℝ):ℝ:=
  actualOldNativeUniformFloorDelta432 L B cd κ/(1+Real.sqrt (1/384:ℝ)*Real.sqrt κ)

theorem actualOldNativeSelectedFloorWeakTolerances432
    (L B:ℕ)(cd κ:ℝ)(hcd:0<cd)(hκ:0<κ):
    let εf:=actualOldNativeSelectedFloorFineTol432 L B cd κ
    let εn:=actualOldNativeSelectedFloorNoiseTol432 L B cd κ
    0<εf ∧ 0<εn ∧
    Real.sqrt (1/384:ℝ)*Real.sqrt cd*(16*εf)≤actualOldNativeUniformFloorDelta432 L B cd κ ∧
    Real.sqrt (1/384:ℝ)*Real.sqrt κ*εn≤actualOldNativeUniformFloorDelta432 L B cd κ:=by
  let δ:=actualOldNativeUniformFloorDelta432 L B cd κ
  let f:=Real.sqrt (1/384:ℝ)*Real.sqrt cd
  let n:=Real.sqrt (1/384:ℝ)*Real.sqrt κ
  have hd:0<δ:=(actualOldNativeSelectedFloorUniformConstants432 L B cd κ hcd hκ).2.2.1
  have hf:0≤f:=by dsimp [f];positivity
  have hn:0≤n:=by dsimp [n];positivity
  have hf1:0<1+16*f:=by linarith
  have hn1:0<1+n:=by linarith
  refine ⟨div_pos hd hf1,div_pos hd hn1,?_,?_⟩
  · change f*(16*(δ/(1+16*f)))≤δ
    calc
      _ = (16*f*δ)/(1+16*f) := by ring
      _ ≤ δ := (div_le_iff₀ hf1).2 (by nlinarith)
  · change n*(δ/(1+n))≤δ
    rw [←mul_div_assoc]
    exact (div_le_iff₀ hn1).2 (by nlinarith)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedFloorWeakTolerances432
