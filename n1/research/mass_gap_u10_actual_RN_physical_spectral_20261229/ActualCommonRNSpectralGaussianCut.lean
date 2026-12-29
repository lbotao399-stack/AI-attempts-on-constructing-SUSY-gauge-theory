import XuGap.ActualCommonRNSpectralStrong
import XuGap.ActualSectorsOppositeRead
noncomputable section
open Set MeasureTheory Filter Topology
namespace XuGap
/-- The actual time-translation zero mode is recovered by a continuous
Gaussian energy multiplier, using its own original joint spectrum. -/
def actualEnergyGaussian (n:ℕ) (p:FourMomentum):ℂ:=
  ((Real.exp (-(p.1^2)))^(n+1):ℝ)

def actualEnergyZeroSymbol (p:FourMomentum):ℂ:=if p.1=0 then 1 else 0

theorem actualEnergyGaussian_unit (n:ℕ) (p:FourMomentum):‖actualEnergyGaussian n p‖≤1:=by
  unfold actualEnergyGaussian
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.exp_nonneg _) _)]
  apply pow_le_one₀ (Real.exp_nonneg _)
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

theorem actualEnergyGaussian_bounded (n:ℕ):BoundedSymbol (actualEnergyGaussian n):=
  ⟨by unfold actualEnergyGaussian; fun_prop,1,actualEnergyGaussian_unit n⟩

theorem actualEnergyZero_bounded:BoundedSymbol actualEnergyZeroSymbol:=
  ⟨by unfold actualEnergyZeroSymbol; exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const measurable_const,
    1,fun p=>by unfold actualEnergyZeroSymbol; split <;> simp⟩

theorem actualEnergyGaussian_limit (p:FourMomentum):
    Tendsto (fun n=>actualEnergyGaussian n p) atTop (𝓝 (actualEnergyZeroSymbol p)):=by
  by_cases hp:p.1=0
  · simp [actualEnergyGaussian,actualEnergyZeroSymbol,hp]
  · have hlt:Real.exp (-(p.1^2))<1:=Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hp])
    have ht:=tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _) hlt
    have hts:=ht.comp (tendsto_atTop_mono (fun n:ℕ=>Nat.le_succ n) tendsto_id)
    have hc:=Complex.continuous_ofReal.continuousAt.tendsto.comp hts
    simpa [actualEnergyGaussian,actualEnergyZeroSymbol,hp,Function.comp_def] using hc

variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
theorem actualEnergyZero_isCut (v:H):S.read actualEnergyZeroSymbol v=S.cut 0 v:=by
  have hz:S.read (fun p=>actualEnergyZeroSymbol p-energySymbol 0 p) v=0:=by
    apply S.future_zero (actualEnergyZero_bounded.diff (energySymbol_bounded 0))
    intro p hp
    have h0:0≤p.1:=(norm_nonneg _).trans hp
    by_cases h:p.1=0
    · simp [actualEnergyZeroSymbol,energySymbol,h]
    · simp [actualEnergyZeroSymbol,energySymbol,h,not_le.mpr (lt_of_le_of_ne h0 (Ne.symm h))]
  rw [S.sub actualEnergyZero_bounded (energySymbol_bounded 0),ContinuousLinearMap.sub_apply] at hz
  exact sub_eq_zero.mp hz

theorem actualEnergyGaussian_strongCut (v:H):
    Tendsto (fun n=>S.read (actualEnergyGaussian n) v) atTop (𝓝 (S.cut 0 v)):=by
  rw [←actualEnergyZero_isCut S v]
  apply S.strong _ _ actualEnergyGaussian_bounded actualEnergyZero_bounded (K:=2)
  · intro n p
    calc
      _≤‖actualEnergyGaussian n p‖+‖actualEnergyZeroSymbol p‖:=norm_sub_le _ _
      _≤1+1:=add_le_add (actualEnergyGaussian_unit n p) (by unfold actualEnergyZeroSymbol; split <;> simp)
      _=2:=by norm_num
  · exact actualEnergyGaussian_limit

#print axioms XuGap.actualEnergyGaussian_limit
#print axioms XuGap.actualEnergyZero_isCut
#print axioms XuGap.actualEnergyGaussian_strongCut
end XuGap
