import XuGap.ActualDiagonalPointBandBounds
import XuGap.ActualDiagonalCompactEquality
noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace XuGap
variable {H ι:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} (F:ContinuumFields S.resolution ι)

/-- Exact original point-form detection: a nonzero true band-compressed
point block implies a nonzero compact real-time smearing on the same
smooth domain. No fictitious sharp-time vacuum vector is needed. -/
theorem actualPointBlock_nonzero_imp_smear (i:ι) (x:Momentum) (j k:ℕ)
    (h:actualCanonicalPointBlock F i x j k≠0):
    ∃ (f:SpaceTest) (v:S.resolution.smooth),HasCompactSupport (⇑f:Momentum→ℂ)∧(F.smear i f).act v≠0:=by
  by_contra! hn
  apply h
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.zero_apply,inner_zero_right,actualCanonicalPointBlock_read]
  let u':S.resolution.smooth:=⟨S.resolution.band j u,S.resolution.band_smooth j u⟩
  let v':S.resolution.smooth:=⟨S.resolution.band k v,S.resolution.band_smooth k v⟩
  change (F.form i).read x u' v'=0
  exact actualDiagonalCompact_equal (fun y=>(F.form i).read y u' v') (fun _=>0)
    ((F.form i).continuous u' v') continuous_const
    (fun f hf=>by
      rw [←F.sample i f hf u' v',hn f v' hf]
      simp)
    (fun f hf=>⟨(f.continuous.mul ((F.form i).continuous u' v')).integrable_of_hasCompactSupport hf.mul_right,
      by simp⟩) x

#print axioms XuGap.actualPointBlock_nonzero_imp_smear
end XuGap
