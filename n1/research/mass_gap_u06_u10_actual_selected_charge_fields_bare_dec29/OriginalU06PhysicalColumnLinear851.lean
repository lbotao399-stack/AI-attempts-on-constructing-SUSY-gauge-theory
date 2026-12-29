import XuGap.OriginalU06RNFullRegister851
import XuGap.OriginalU06RNColumnContinuity851
namespace XuGap.NativeSchwartz
noncomputable section
open Set Filter Topology
open scoped BigOperators
variable {H ι J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (M:ι→OriginalU06HeatFamily851 S) (b:J→ι)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
include hM in
theorem originalU06PhysicalColumnLinear851 (i:ι) (f:SpaceTest) (A:Finset J) (c:J→ℂ)
 (h: (F.smear i f).act=∑ j∈A,c j•(F.smear (b j) f).act) (k:ℕ):
    (originalU06RNFullRegister851 (M i) f).cols k=∑ j∈A,c j•(originalU06RNFullRegister851 (M (b j)) f).cols k:=by
  apply ContinuousLinearMap.ext
  intro z
  let v:S.resolution.smooth:=⟨S.resolution.band k z,S.resolution.band_smooth k z⟩
  have he:=congrArg (fun E:Module.End ℂ S.resolution.smooth=>(E v:H)) h
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,Submodule.coe_sum,Submodule.coe_smul,hM] at he
  -- Actual col has right support; read original field on literal band-k vector.
  have hcol (j:ι):
      (originalU06RNFullRegister851 (M j) f).cols k z=(originalU06ActualSmear851 (M j) f v:H):=by
    have hs:=congrArg (fun E:H→L[ℂ]H=>E z) (originalU06RNFullSupport851 (M j) f k)
    exact hs.symm.trans (originalU06RNFullRegister_band851 (M j) f k z)
  simpa only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,hcol] using he

include hM in
theorem originalU06PhysicalColumnLinearTendsto851 (i:ι) (iq:ℕ→ι)
 (f:SpaceTest) (fq:ℕ→SpaceTest) (A:Finset J) (c:J→ℂ) (cq:ℕ→J→ℂ)
 (hf:Tendsto fq atTop (𝓝 f)) (hc:∀ j∈A,Tendsto (fun n=>cq n j) atTop (𝓝 (c j)))
 (h:(F.smear i f).act=∑ j∈A,c j•(F.smear (b j) f).act)
 (hq:∀ n,(F.smear (iq n) (fq n)).act=∑ j∈A,cq n j•(F.smear (b j) (fq n)).act) (k:ℕ):
    Tendsto (fun n=>(originalU06RNFullRegister851 (M (iq n)) (fq n)).cols k)
      atTop (𝓝 ((originalU06RNFullRegister851 (M i) f).cols k)):=by
  have he (n:ℕ): (originalU06RNFullRegister851 (M (iq n)) (fq n)).cols k=
      ∑ j∈A,cq n j•(originalU06RNFullRegister851 (M (b j)) (fq n)).cols k:=
    originalU06PhysicalColumnLinear851 F M b hM _ _ A _ (hq n) k
  simp_rw [he,originalU06PhysicalColumnLinear851 F M b hM i f A c h k]
  exact originalU06RNColumnFiniteLabelTendsto851 (M ∘ b) A cq c hf hc k
#print axioms originalU06PhysicalColumnLinear851
#print axioms originalU06PhysicalColumnLinearTendsto851
end
end XuGap.NativeSchwartz
