import XuGap.OriginalU06ActualLocality851
import XuGap.ActualCommonRNContinuumFields
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace ComplexConjugate
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (M:OriginalU06HeatFamily851 S) (f:SpaceTest)

def originalU06ActualRapidMap851 : ActualRapidBandMap S.resolution :=
  originalU06CompactMap851 S (originalU06ActualBlock851 M f) M.degree
    (originalU06ActualBlock_left851 M f) (originalU06ActualBlock_transfer851 M f)

def originalU06RNFullRegister851 : ActualRNFullFieldRegister S.resolution := by
  let A:=originalU06ActualRapidMap851 M f
  let K:=A.size.choose
  let m:=A.size.choose_spec.choose
  have hs:=A.size.choose_spec.choose_spec
  let L (r:ℕ):ℝ:=(A.rapid r).choose
  let N (r:ℕ):ℕ:=(A.rapid r).choose_spec.choose
  have hr (r:ℕ):= (A.rapid r).choose_spec.choose_spec
  exact {
    cols:=A.column
    m:=m
    K:=K
    Knonneg:=hs.1
    Kbound:=hs.2
    M:=N
    L:=L
    Lnonneg:=fun r=>(hr r).1
    Lbound:=by
      intro r j k
      have hpow:0<(1+(k:ℝ))^r:=by positivity
      rw [mul_comm,←le_div_iff₀ hpow]
      apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg (hr r).1 (by positivity)) hpow.le)
      intro v
      rw [ContinuousLinearMap.mul_apply,div_mul_eq_mul_div,le_div_iff₀ hpow,mul_comm]
      exact (hr r).2 k j v
  }

theorem originalU06RNFullRegister_cols851 (k:ℕ):
    (originalU06RNFullRegister851 M f).cols k=
      actualBlockColumn (originalU06ActualBlock851 M f) k:=rfl

theorem originalU06RNFullRegister_act851:
    (originalU06RNFullRegister851 M f).act=originalU06ActualSmear851 M f:=by
  ext v
  rfl

theorem originalU06RNFullRegister_band851 (k:ℕ) (v:H):
    (originalU06RNFullRegister851 M f).cols k (S.resolution.band k v)=
    (originalU06ActualSmear851 M f ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩:H):=by
  change (originalU06ActualRapidMap851 M f).column k (S.resolution.band k v)=
    (originalU06ActualRapidMap851 M f).value S.resolution
      ⟨S.resolution.band k v,S.resolution.band_smooth k v⟩
  exact ((originalU06ActualRapidMap851 M f).value_on_band S.resolution k v).symm

variable (B:OriginalU06HeatFamily851 S)
  (hAdj:∀ (t:ℝ),0<t→∀ u v:H,⟪u,B.matrix t v⟫_ℂ=conj ⟪v,M.matrix t u⟫_ℂ)
include hAdj in
theorem originalU06RNFullRegister_dagger851 (j k:ℕ) (v u:H):
    ⟪(originalU06RNFullRegister851 M f).cols j (S.resolution.band j v),S.resolution.band k u⟫_ℂ=
      ⟪S.resolution.band j v,(originalU06RNFullRegister851 B (originalU06CompactConj851 f)).cols k (S.resolution.band k u)⟫_ℂ := by
  rw [originalU06RNFullRegister_band851,originalU06RNFullRegister_band851]
  exact originalU06ActualSmear_adjoint851 M B hAdj f ⟨S.resolution.band j v,S.resolution.band_smooth j v⟩ ⟨S.resolution.band k u,S.resolution.band_smooth k u⟩

#print axioms originalU06RNFullRegister851
#print axioms originalU06RNFullRegister_act851
#print axioms originalU06RNFullRegister_band851
#print axioms originalU06RNFullRegister_dagger851
end
end XuGap.NativeSchwartz
