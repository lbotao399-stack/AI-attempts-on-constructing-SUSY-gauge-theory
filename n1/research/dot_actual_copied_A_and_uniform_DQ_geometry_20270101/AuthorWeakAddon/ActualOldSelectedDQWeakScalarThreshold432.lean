import ActualOldNativeRawUniformThresholdSpec432

/-! One scalar local weak chord radius simultaneously pays the actual
before-period physical DQ comparison and true original site/bond
success mask. All quantities except the eventual weak field are fixed
before physical period. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
noncomputable section
theorem actualOldSelectedDQWeakScalarThreshold432(K:ℕ)(δ δF δQ:ℝ)
    (hδ:0<δ)(hF:0<δF)(hQ:0<δQ):
    ∃α0:ℝ,0<α0∧∀α:ℝ,0≤α→α≤α0→
      3*(K:ℝ)*α<δ∧(3*(K:ℝ))^2*α<δ∧
      3*(K:ℝ)*α≤actualOldNativeUniformDeltaF432∧
      3*actualOldNativeUniformLogBound432 (3*(K:ℝ)*α)<δ∧
      25*(K:ℝ)*α<1∧3*(K:ℝ)*α<δF∧(25*(K:ℝ)*α)^2/2<δQ:=by
  let C:ℝ:=3*(Real.pi/2)*(Real.pi/2+2)*12*(3*(K:ℝ))
  let A:ℝ:=1+3*(K:ℝ)+(3*(K:ℝ))^2+C+25*(K:ℝ)
  let m:ℝ:=min δ (min actualOldNativeUniformDeltaF432 (min δF (min 1 δQ)))
  have hC:0≤C:=by positivity
  have hA:0<A:=by positivity
  have hm:0<m:=by
    dsimp [m]
    exact lt_min hδ (lt_min actualOldNativeUniformThresholdSpec432.2.1 (lt_min hF (lt_min (by norm_num) hQ)))
  refine ⟨m/(2*A),by positivity,?_⟩
  intro α hα ha
  have hmain:A*α≤m/2:=by
    have he:α*(2*A)≤m:=(le_div_iff₀ (by positivity : 0<2*A)).mp ha
    linarith
  have hprod:∀B:ℝ,0≤B→B≤A→B*α<m:=by
    intro B _ hB
    exact (mul_le_mul_of_nonneg_right hB hα).trans_lt (hmain.trans_lt (by linarith))
  have h3:3*(K:ℝ)*α<m:=hprod _ (by positivity) (by dsimp [A]; nlinarith [hC,sq_nonneg (3*(K:ℝ))])
  have h32:(3*(K:ℝ))^2*α<m:=hprod _ (by positivity) (by dsimp [A]; nlinarith [hC])
  have hCα:C*α<m:=hprod _ hC (by dsimp [A]; nlinarith [sq_nonneg (3*(K:ℝ))])
  have h25:25*(K:ℝ)*α<m:=hprod _ (by positivity) (by dsimp [A]; nlinarith [hC,sq_nonneg (3*(K:ℝ))])
  have hmδ:m≤δ:=min_le_left _ _
  have hmΔ:m≤actualOldNativeUniformDeltaF432:=(min_le_right _ _).trans (min_le_left _ _)
  have hmF:m≤δF:=(min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hm1:m≤1:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmQ:m≤δQ:=(min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have h25one:=h25.trans_le hm1
  have h25Q:=h25.trans_le hmQ
  have hsq:(25*(K:ℝ)*α)^2/2<δQ:=by
    have hz:0≤25*(K:ℝ)*α:=by positivity
    have hmul: (25*(K:ℝ)*α)*(25*(K:ℝ)*α)≤25*(K:ℝ)*α:=by
      exact (mul_le_mul_of_nonneg_left h25one.le hz).trans_eq (mul_one _)
    nlinarith
  refine ⟨h3.trans_le hmδ,h32.trans_le hmδ,(h3.trans_le hmΔ).le,?_,h25one,h3.trans_le hmF,hsq⟩
  have he:3*actualOldNativeUniformLogBound432 (3*(K:ℝ)*α)=C*α:=by
    unfold actualOldNativeUniformLogBound432 C
    ring
  rw [he]
  exact hCα.trans_le hmδ
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSelectedDQWeakScalarThreshold432
