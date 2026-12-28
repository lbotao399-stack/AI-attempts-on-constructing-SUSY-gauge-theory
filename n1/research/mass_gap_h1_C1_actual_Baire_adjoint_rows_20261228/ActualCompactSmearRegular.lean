import XuGap.ActualSmoothUniformBound
import XuGap.ContinuumDomain
noncomputable section
open MeasureTheory Set Topology
open scoped InnerProductSpace SchwartzMap
namespace XuGap
variable {H ι:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (X:ContinuumFields S.resolution ι)
theorem actualCompactSmear_weakBound (i:ι) (f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (u v:S.resolution.smooth):
    ‖⟪(u:H),((X.smear i f).act v:H)⟫_ℂ‖≤
      (4*(X.form i).C*(∫ x,‖f x‖))*S.resolution.pieces.p ((X.form i).m+2) u*
        S.resolution.pieces.p ((X.form i).m+2) v:=by
  rw [X.sample i f hf]
  let D:=4*(X.form i).C*S.resolution.pieces.p ((X.form i).m+2) u*
    S.resolution.pieces.p ((X.form i).m+2) v
  have hi:Integrable (fun x=>‖f x‖*D):=f.integrable.norm.mul_const D
  refine (norm_integral_le_integral_norm _).trans ?_
  have hb:∀ x:Momentum,‖f x*(X.form i).read x u v‖≤‖f x‖*D:=by
    intro x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((X.form i).bound x u v) (norm_nonneg _)
  calc
    _ ≤ ∫ x,‖f x‖*D:=integral_mono_of_nonneg (Filter.Eventually.of_forall fun x=>norm_nonneg _) hi (Filter.Eventually.of_forall hb)
    _ = _ := by rw [integral_mul_const]; unfold D; ring
omit [CompleteSpace H] in
theorem actualSpectralSlice_hermitian (j:ℕ) (u v:H):
    ⟪S.resolution.band j u,v⟫_ℂ=⟪u,S.resolution.band j v⟫_ℂ:=by
  have h:(fun p=>star (sliceSymbol j p))=sliceSymbol j:=by
    funext p
    unfold sliceSymbol
    split <;> simp
  change ⟪S.read (sliceSymbol j) u,v⟫_ℂ=⟪u,S.read (sliceSymbol j) v⟫_ℂ
  rw [S.starLaw (slice_bounded j),h]
theorem actualCompactSmear_bandBound (i:ι) (f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)) (m j:ℕ) :
    ∃ C:ℝ,0≤C∧∀ v:S.resolution.smooth,
        S.resolution.pieces.weight m j ((X.smear i f).act v)≤C*S.resolution.pieces.p ((X.form i).m+2) v:=by
  let d:=(X.form i).m+2
  let K:=4*(X.form i).C*(∫ x,‖f x‖)
  have hK:0≤K:=by unfold K; exact mul_nonneg (mul_nonneg (by norm_num) (X.form i).nonneg) (integral_nonneg fun x=>norm_nonneg _)
  refine ⟨(1+(j:ℝ))^m*K*(1+(j:ℝ))^d,by positivity,fun v=>?_⟩
  let w:= (X.smear i f).act v
  let u:S.resolution.smooth:=⟨S.resolution.band j w,S.resolution.band_smooth j w⟩
  have hu:S.resolution.pieces.p d u≤(1+(j:ℝ))^d*‖(u:H)‖:=by
    apply S.resolution.pieces.least
    intro k
    change (1+(k:ℝ))^d*‖S.resolution.band k (S.resolution.band j w)‖≤_
    rw [S.resolution.diagonal]
    split
    next h=>subst k;exact le_rfl
    next _=>simp only [norm_zero,mul_zero];positivity
  have he:⟪(u:H),(w:H)⟫_ℂ=⟪(u:H),(u:H)⟫_ℂ:=by
    change ⟪S.resolution.band j w,(w:H)⟫_ℂ=_
    have hdiag:S.resolution.band j (u:H)=u:=by change S.resolution.band j (S.resolution.band j w)=_;rw [S.resolution.diagonal,if_pos rfl]
    calc
      _ = ⟪(w:H),(u:H)⟫_ℂ:=actualSpectralSlice_hermitian (S:=S) j w w
      _ = ⟪(w:H),S.resolution.band j (u:H)⟫_ℂ:=by rw [hdiag]
      _ = _ := (actualSpectralSlice_hermitian (S:=S) j w u).symm
  have hb:=actualCompactSmear_weakBound X i f hf u v
  change ‖⟪(u:H),(w:H)⟫_ℂ‖≤K*S.resolution.pieces.p d u*S.resolution.pieces.p d v at hb
  rw [he,inner_self_eq_norm_sq_to_K] at hb
  have hb':‖(u:H)‖^2≤K*((1+(j:ℝ))^d*‖(u:H)‖)*S.resolution.pieces.p d v:=by
    simpa using hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hK) (apply_nonneg _ _))
  have ht:‖(u:H)‖≤K*(1+(j:ℝ))^d*S.resolution.pieces.p d v:=by
    by_cases h0:‖(u:H)‖=0
    · rw [h0];positivity
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      calc
        _ ≤ K*((1+(j:ℝ))^d*‖(u:H)‖)*S.resolution.pieces.p d v:=by simpa [pow_two] using hb'
        _ = _:=by ring
  rw [EnergyPieces.weight_apply]
  change (1+(j:ℝ))^m*‖(u:H)‖≤_
  exact (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq (by ring)
theorem actualCompactSmear_regular (i:ι) (f:SpaceTest)
    (hf:HasCompactSupport (⇑f:Momentum→ℂ)):ActualSeminormRegular S (X.smear i f).act:=by
  apply actualSmoothUniform_regular_ofBands S
  intro m j
  obtain ⟨C,hC,h⟩:=actualCompactSmear_bandBound X i f hf m j
  exact ⟨_,C,hC,h⟩
#print axioms XuGap.actualCompactSmear_weakBound
#print axioms XuGap.actualSpectralSlice_hermitian
#print axioms XuGap.actualCompactSmear_bandBound
#print axioms XuGap.actualCompactSmear_regular
end XuGap
