import XuGap.ActualUnitSimpleEnergy
import XuGap.AxisMotion
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace
namespace XuGap
theorem actualTimePhase_error (a b t:ℝ):
    ‖timePhase a t-timePhase b t‖≤4* |t| * |a-b|:=by
  have h:=wave_error (a,(0:Spatial)) (b,(0:Spatial)) (t • axis 0)
  rw [axis_split,axis_wave,axis_wave,component_zero,component_zero,norm_smul,Real.norm_eq_abs,time_axis_norm,mul_one] at h
  rw [Prod.dist_eq,max_eq_left (by simpa using (dist_nonneg : 0 ≤ dist a b)),Real.dist_eq] at h
  exact h
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (S:JointSpectrum H)
 (j:ℕ) (g:BandGrid (j+1:ℝ))
theorem actualUnitSimpleEnergy_contract (n:ℕ) (t:ℝ):‖(actualUnitSimpleEnergy S j g).wave n t‖≤1:=by
  rw [actualUnitSimpleEnergy_expand]
  obtain ⟨_,_,h⟩:=actualUnitStepSymbol_bounded j g n t
  apply S.cost (actualUnitStepSymbol_bounded j g n t)
  intro p
  unfold actualUnitStepSymbol
  rw [norm_mul,timePhase_norm,one_mul]
  exact slice_unit j p
theorem actualUnitSimpleEnergy_approx (n:ℕ) (t:ℝ):
    ‖(actualUnitSimpleEnergy S j g).wave n t-S.read (actualUnitWaveSymbol j t)‖≤4* |t| *(1/((n:ℝ)+1)):=by
  rw [actualUnitSimpleEnergy_expand,←S.sub (actualUnitStepSymbol_bounded j g n t) (actualUnitWaveSymbol_bounded j t)]
  apply S.future_cost ((actualUnitStepSymbol_bounded j g n t).diff (actualUnitWaveSymbol_bounded j t)) (by positivity)
  intro p hp
  unfold actualUnitStepSymbol actualUnitWaveSymbol sliceSymbol
  split
  next h =>
    rw [mul_one,mul_one]
    have hlow:(j:ℝ)≤p.1:=by
      rcases h.1 with h0|hlt
      · simpa only [h0,Nat.cast_zero] using (norm_nonneg p.2).trans hp
      · exact hlt.le
    have he:=actualTimePhase_error (actualUnitClamp j ((g.q n) p).1) p.1 t
    refine he.trans (mul_le_mul_of_nonneg_left ((actualUnitClamp_error j _ _ ⟨hlow,h.2⟩).trans ?_) (by positivity))
    have hdist:|((g.q n) p).1-p.1|≤dist p ((g.q n) p):=by
      rw [dist_comm p,Prod.dist_eq,Real.dist_eq]
      exact le_max_left _ _
    exact hdist.trans (g.dist_le n p (mesh_ball hp h.2))
  next h =>
    rw [mul_zero,mul_zero,sub_self,norm_zero]
    positivity
def actualIntervalGroupFromSpectrum:IntervalGroup H j where
  toSimpleEnergy:=actualUnitSimpleEnergy S j g
  actual t:=S.read (actualUnitWaveSymbol j t)
  contract:=actualUnitSimpleEnergy_contract S j g
  realize:=fun t=>by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _=>norm_nonneg _) (actualUnitSimpleEnergy_approx S j g · t)
      (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (4* |t|))
theorem actualIntervalGroup_actual (t:ℝ):
    (actualIntervalGroupFromSpectrum S j g).actual t=S.move (t • axis 0)*S.resolution.band j:=by
  change S.read (actualUnitWaveSymbol j t)=S.read (translationWave (splitPosition (t • axis 0)))*S.read (sliceSymbol j)
  rw [←S.mul (translationWave_bounded _) (slice_bounded _)]
  congr 1
  funext p
  rw [axis_split,axis_wave,component_zero]
  rfl
#print axioms XuGap.actualTimePhase_error
#print axioms XuGap.actualUnitSimpleEnergy_contract
#print axioms XuGap.actualUnitSimpleEnergy_approx
#print axioms XuGap.actualIntervalGroupFromSpectrum
#print axioms XuGap.actualIntervalGroup_actual
end XuGap
