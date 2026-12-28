import XuGap.ActualSpatialAxisRotation
import XuGap.PhysicalBand
noncomputable section
open MeasureTheory Filter Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
def actualRotateTest (R:Momentum≃ₗᵢ[ℝ]Momentum) (f:𝓢(Momentum,ℂ)):𝓢(Momentum,ℂ):=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ R.symm.toContinuousLinearEquiv f
theorem actualRotateTest_apply (R:Momentum≃ₗᵢ[ℝ]Momentum) (f:𝓢(Momentum,ℂ)) (x:Momentum):
    actualRotateTest R f x=f (R.symm x):=rfl
theorem actualRotateTest_freq (R:Momentum≃ₗᵢ[ℝ]Momentum) (f:𝓢(Momentum,ℂ)) (θ:ℝ) (k:Momentum):
    actualRotateTest R f (θ⁻¹ • R k)=f (θ⁻¹ • k):=by
  rw [actualRotateTest_apply,map_smul,LinearIsometryEquiv.symm_apply_apply]
theorem actualOffsetPhase_rotate (R:Momentum≃ₗᵢ[ℝ]Momentum) (k x:Momentum):
    offsetPhase (R k) x=offsetPhase k (R.symm x):=by
  unfold offsetPhase
  rw [←R.inner_map_map (R.symm x) k,R.apply_symm_apply]
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
 {E:ℝ} {A:Momentum→Y} (B:TransferBand E A) (R:Momentum≃ₗᵢ[ℝ]Momentum)
def actualTransferRotate:TransferBand E (fun x=>A (R.symm x)) where
  waves:=⟨B.waves.size,fun n i=>R (B.waves.freq n i),B.waves.coeff⟩
  size n i:=by change ‖R (B.waves.freq n i)‖≤_;rw [R.norm_map];exact B.size n i
  M:=B.M
  bounded n x:=by
    change ‖∑ i∈Finset.range (B.waves.size n),offsetPhase (R (B.waves.freq n i)) x • B.waves.coeff n i‖≤_
    simp_rw [actualOffsetPhase_rotate R]
    exact B.bounded n _
  limit x:=by
    change Tendsto (fun n=>∑ i∈Finset.range (B.waves.size n),offsetPhase (R (B.waves.freq n i)) x • B.waves.coeff n i)
      atTop (𝓝 (A (R.symm x)))
    simp_rw [actualOffsetPhase_rotate R]
    exact B.limit _
  shift x:=B.shift (R.symm x)
  norm x:=B.norm _
  cov x y:=by rw [B.cov,map_add]
variable [CompleteSpace Y]
include B in
theorem actualTransferRotate_read (θ:ℝ) (f:𝓢(Momentum,ℂ)):
    shellRead f θ A=shellRead (actualRotateTest R f) θ (fun x=>A (R.symm x)):=by
  have h1:=B.read f θ
  have h2:=(actualTransferRotate B R).read (actualRotateTest R f) θ
  apply tendsto_nhds_unique h1
  refine h2.congr ?_
  intro n
  simp only [actualTransferRotate,FiniteWaves.eval]
  apply Finset.sum_congr rfl
  intro i hi
  rw [actualRotateTest_freq R]
#print axioms XuGap.actualRotateTest_apply
#print axioms XuGap.actualRotateTest_freq
#print axioms XuGap.actualOffsetPhase_rotate
#print axioms XuGap.actualTransferRotate
#print axioms XuGap.actualTransferRotate_read
end XuGap
