import XuGap.OriginalU06ActualCompactRead851
import XuGap.OriginalU11RawWordWard851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory
open scoped InnerProductSpace SchwartzMap ComplexConjugate
variable {H V:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V] (S:JointSpectrum H)
 (K:OriginalU11RawFlux851 (V:=V) S)
 (M N:OriginalU06HeatFamily851 S)

omit [CompleteSpace H] in
theorem originalU11PointRead_integrable851 (f:SpaceTest) (u v:S.resolution.smooth):
    Integrable (fun x:Momentum=>f x*originalU06Read851 M x u v) := by
  let c:=originalU06OriginCost851 M*S.resolution.pieces.p (M.degree+2) u*
    S.resolution.pieces.p (M.degree+2) v
  have hc:0≤c:=by unfold c; exact mul_nonneg (mul_nonneg (originalU06OriginCost_nonneg851 M)
    (apply_nonneg _ _)) (apply_nonneg _ _)
  have h:Integrable (fun x:Momentum=>c*‖f x‖):=f.integrable.norm.const_mul c
  apply h.mono' (((f.continuous.mul (originalU06Read_cont851 M u v)).aestronglyMeasurable))
  filter_upwards with x
  rw [norm_mul]
  exact (mul_le_mul_of_nonneg_left (originalU06Read_bound851 M x u v) (norm_nonneg _)).trans_eq (by unfold c;ring)

theorem originalU11CompactPointWard851 (f:SpaceTest) (p:Bool)
    (q b:Module.End ℂ V)
    (h:∀ (x:Momentum) (u v:V),
      (if p then originalU06Read851 M x (K.read (b v)) (K.read u)+
        originalU06Read851 M x (K.read v) (K.read (q u))
       else originalU06Read851 M x (K.read (b v)) (K.read u)-
        originalU06Read851 M x (K.read v) (K.read (q u))) =
        originalU06Read851 N x (K.read v) (K.read u))
    (u v:V):
    (if p then
      ⟪(originalU06ActualSmear851 M f (K.read u):H),(K.read (b v):H)⟫_ℂ+
      ⟪(originalU06ActualSmear851 M f (K.read (q u)):H),(K.read v:H)⟫_ℂ
    else
      ⟪(originalU06ActualSmear851 M f (K.read u):H),(K.read (b v):H)⟫_ℂ-
      ⟪(originalU06ActualSmear851 M f (K.read (q u)):H),(K.read v:H)⟫_ℂ)=
      ⟪(originalU06ActualSmear851 N f (K.read u):H),(K.read v:H)⟫_ℂ := by
  have hA:=originalU11PointRead_integrable851 S M f (K.read (b v)) (K.read u)
  have hB:=originalU11PointRead_integrable851 S M f (K.read v) (K.read (q u))
  have eqA:=originalU06ActualSmear_sample851 M f (K.read (b v)) (K.read u)
  have eqB:=originalU06ActualSmear_sample851 M f (K.read v) (K.read (q u))
  have eqN:=originalU06ActualSmear_sample851 N f (K.read v) (K.read u)
  change _ = ∫ x:Momentum,f x*originalU06Read851 M x (K.read (b v)) (K.read u) at eqA
  change _ = ∫ x:Momentum,f x*originalU06Read851 M x (K.read v) (K.read (q u)) at eqB
  change _ = ∫ x:Momentum,f x*originalU06Read851 N x (K.read v) (K.read u) at eqN
  have hEq: (if p then
      (⟪(K.read (b v):H),(originalU06ActualSmear851 M f (K.read u):H)⟫_ℂ+
       ⟪(K.read v:H),(originalU06ActualSmear851 M f (K.read (q u)):H)⟫_ℂ)
    else
      (⟪(K.read (b v):H),(originalU06ActualSmear851 M f (K.read u):H)⟫_ℂ-
       ⟪(K.read v:H),(originalU06ActualSmear851 M f (K.read (q u)):H)⟫_ℂ))=
      ⟪(K.read v:H),(originalU06ActualSmear851 N f (K.read u):H)⟫_ℂ := by
    rw [eqA,eqB,eqN]
    cases p
    · simp only [Bool.false_eq_true,if_false,←integral_sub hA hB]
      apply integral_congr_ae
      filter_upwards with x
      rw [←mul_sub]
      exact congrArg (fun z:ℂ=>f x*z) (by simpa using h x u v)
    · simp only [if_true,←integral_add hA hB]
      apply integral_congr_ae
      filter_upwards with x
      rw [←mul_add]
      exact congrArg (fun z:ℂ=>f x*z) (by simpa using h x u v)
  have hConj:=congrArg (starRingEnd ℂ) hEq
  cases p <;> simpa [inner_conj_symm] using hConj

#print axioms originalU11PointRead_integrable851
#print axioms originalU11CompactPointWard851
end
end XuGap.NativeSchwartz
