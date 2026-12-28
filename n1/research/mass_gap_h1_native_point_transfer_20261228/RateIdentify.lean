import D4Bridge.RateTest

/-! The compact test reads the original pair, including the
pointwise real power and the volume change. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ) (d : ℝ)

theorem rate_identifies (he : ∀ i, 0 < e i) {η : ℝ} {f : SpaceTest}
    (hf : LocalTest η f) :
    Identifies S e (rateArray S e (X.fields.form a) d) f
      (fun i => (X.fields.smear a (rateTest (he i) d f)).act) := by
  intro l m i v
  rw [rate_sample S e (X.fields.form a) d (he i),ContinuousLinearMap.smul_apply,
      ← physical_identifies X a e he hf l m i v]
  apply ext_inner_left ℂ
  intro u
  rw [inner_smul_right]
  have h (g : SpaceTest) (hc : HasCompactSupport ⇑g) :
      ⟪u,originalNativeFieldBlock S e (fun _ => (X.fields.smear a g).act) l m i v⟫_ℂ =
      ∫ x, g x * (X.fields.form a).read x ((S.input (e i*l)).includeBand u)
        ((S.input (e i*m)).includeBand v) := by
    change ⟪u,S.cut (e i*l) ((X.fields.smear a g).act
      ((S.input (e i*m)).includeBand v))⟫_ℂ = _
    rw [← (S.cut_band _).hermitian]
    exact X.fields.sample a g hc ((S.input (e i*l)).includeBand u)
      ((S.input (e i*m)).includeBand v)
  change ⟪u,originalNativeFieldBlock S e
    (fun _ => (X.fields.smear a (rateTest (he i) d f)).act) l m i v⟫_ℂ =
    _ * ⟪u,originalNativeFieldBlock S e
      (fun _ => (X.fields.smear a (fifthTest (he i) f)).act) l m i v⟫_ℂ
  rw [h _ (compact_of_local (rate_local (he i) d hf)),
      h _ (compact_of_local (fifth_local (he i) hf)),← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x =>
    mul_assoc (rateFactor d (e i)) (fifthTest (he i) f x) _)

theorem rate_forward (he : ∀ i, 0 < e i)
    {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) :
    (fun i => (X.fields.smear a (rateTest (he i) d f)).act) =
      actualScaledReadF X e a f (fun i => ↑((e i)^(-d))) := by
  funext i
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪(u:H),((X.fields.smear a (rateTest (he i) d f)).act v:H)⟫_ℂ =
    ⟪(u:H),(↑((e i)^(-d)) : ℂ) • ((X.fields.smear a (actualScaleProfile (e i) f)).act v:H)⟫_ℂ
  rw [inner_smul_right,X.fields.sample _ _ (compact_of_local (rate_local (he i) d hf)),
    X.fields.sample _ _ (actualScaleProfile_compact _ (he i) _ (compact_of_local hf)),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [rate_profile,mul_assoc])

#print axioms XuGap.NativeSchwartz.rate_identifies
#print axioms XuGap.NativeSchwartz.rate_forward
end XuGap.NativeSchwartz
