import XuGap.ActualCommonRNBoundedSlabHeat
noncomputable section
open Filter Topology MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H)

/-- The original free comparison's long-time heat projection is the
same zero-energy spectral cut, not a separately chosen limiting scalar. -/
theorem actualPhysicalHeat_longTime (v:H):
    Tendsto (fun n:ℕ=>S.read (actualPhysicalHeatSymbol (n:ℝ)) v) atTop (𝓝 (S.cut 0 v)):=by
  unfold JointSpectrum.cut
  refine S.strong (fun n:ℕ=>actualPhysicalHeatSymbol (n:ℝ)) (energySymbol 0)
    (fun n=>actualPhysicalHeat_bounded _ (Nat.cast_nonneg n))
    (energySymbol_bounded 0) (K:=2) ?_ ?_ v
  · intro n p
    have h1:‖actualPhysicalHeatSymbol (n:ℝ) p‖≤1:=by
      unfold actualPhysicalHeatSymbol
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) (le_max_right _ _))
    exact (norm_sub_le _ _).trans (by linarith [energySymbol_unit 0 p])
  · intro p
    by_cases hp:p.1≤0
    · have he:∀ n:ℕ,actualPhysicalHeatSymbol (n:ℝ) p=energySymbol 0 p:=by
        intro n
        simp [actualPhysicalHeatSymbol,energySymbol,hp,max_eq_right hp]
      simpa only [he] using (tendsto_const_nhds: Tendsto (fun _:ℕ=>energySymbol 0 p) atTop (𝓝 (energySymbol 0 p)))
    · have hpos:0<p.1:=lt_of_not_ge hp
      have hbot:Tendsto (fun n:ℕ=>-(p.1)*(n:ℝ)) atTop atBot:=
        tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hpos)
      have hreal:=Real.tendsto_exp_atBot.comp hbot
      have hc:=Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
      simpa [Function.comp_def,actualPhysicalHeatSymbol,energySymbol,hp,max_eq_left hpos.le,mul_comm] using hc

variable [CompleteSpace H]
/-- The free two-field word is precisely O†OΩ. The spectral rank-one
vacuum statement alone gives the original Eq14 long-T scalar. -/
theorem actualFreeSlabHeatLongTime (Ω:H) (hΩ:‖Ω‖=1)
    (hRank:∀ v:H,S.cut 0 v=⟪Ω,v⟫_ℂ•Ω) (O:H→L[ℂ]H):
    Tendsto (fun T:ℕ=>‖S.read (actualPhysicalHeatSymbol (T:ℝ))
      (ContinuousLinearMap.adjoint O (O Ω))‖^2) atTop (𝓝 ((‖O Ω‖^2)^2)):=by
  let Y:=ContinuousLinearMap.adjoint O (O Ω)
  have h:=((actualPhysicalHeat_longTime S Y).norm).pow 2
  rw [hRank] at h
  have he:⟪Ω,Y⟫_ℂ=(‖O Ω‖^2:ℂ):=by
    dsimp [Y]
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact inner_self_eq_norm_sq_to_K _
  rw [he,norm_smul,hΩ,mul_one,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
  exact h
#print axioms XuGap.actualPhysicalHeat_longTime
#print axioms XuGap.actualFreeSlabHeatLongTime
end XuGap
