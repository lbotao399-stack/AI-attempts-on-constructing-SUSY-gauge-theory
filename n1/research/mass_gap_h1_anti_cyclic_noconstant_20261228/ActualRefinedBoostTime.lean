import XuGap.ActualFixedTransferTimeUndo
import XuGap.ActualTransferBoostGeometry
noncomputable section
open MeasureTheory Real Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
def actualBoostTimeAxis (t:ℝ):Momentum:=
  (WithLp.equiv 2 (Fin 4→ℝ)).symm ![(1/t+t)/2,0,0,(1/t-t)/2]
theorem actualBoostTimeAxis_inner (t:ℝ) (k:Momentum):
    ⟪actualBoostTimeAxis t,k⟫_ℝ=boostTime t k:=by
  rw [PiLp.inner_apply,Fin.sum_univ_four]
  simp only [RCLike.inner_apply,conj_trivial]
  change k 0*((1/t+t)/2)+k 1*0+k 2*0+k 3*((1/t-t)/2)=_
  unfold boostTime
  ring
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
theorem actualRefinedBoost_time_undo {R:ℝ} (hR:0<R):
    ∃ b:ContDiffBump (0:ℝ),∀ (S:JointSpectrum H) (E L s:ℝ),
      0<E→0≤L→0<s→E*s≤1→∀ (Y:H→L[ℂ] H) (f:𝓢(Momentum,ℂ)),
      (∀ k:Momentum,f k≠0→‖k‖≤R)→
      ‖shellRead f (E*s) (S.moving Y (E*L) 1)‖≤
        2*‖timeAverage b (actualTimeBand S (E*L) (actualBoostTimeAxis (E*s)))
          (shellRead f (E*s) (S.moving Y (E*L) 1))‖:=by
  obtain ⟨b,hb⟩:=actualFixedTransferTime_undo (H:=H) hR
  refine ⟨b,fun S E L s hE hL hs h Y f hf=>?_⟩
  apply hb S (E*L) (mul_nonneg hE.le hL) (actualBoostTimeAxis (E*s)) Y f (E*s)
  intro k hk
  have hn:=hf _ hk
  rw [norm_smul,norm_inv,Real.norm_of_nonneg (mul_pos hE hs).le,inv_mul_eq_div,div_le_iff₀ (mul_pos hE hs)] at hn
  rw [actualBoostTimeAxis_inner]
  exact actualTransferBoost_time_fixed hE hs h hn

#print axioms XuGap.actualBoostTimeAxis_inner
#print axioms XuGap.actualRefinedBoost_time_undo
end XuGap
