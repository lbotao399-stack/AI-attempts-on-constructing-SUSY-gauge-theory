import D4Bridge.DyadicSector
import XuGap.ActualNativeEq15ScaledRead

/-! The normalized test and the fourth-power volume profile give
identical actions before taking any limit. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}

    {ι L : Type*} [Group L] [TopologicalSpace L]
    (X : ContinuumSector S L ι) (a : ι) (e : ℕ → ℝ)

theorem fifth_profile {E : ℝ} (he : 0 < E) (f : SpaceTest) (x : Momentum) :
    fifthTest he f x = (↑(E^(-(5:ℝ))) : ℂ) * actualScaleProfile E f x := by
  rw [fifth_apply,actualScaleProfile_apply E he,Real.rpow_neg he.le,
    show E^(5:ℝ) = E^(5:ℕ) by norm_cast]
  rw [Complex.real_smul]
  push_cast
  have hn : (E:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  field_simp
  ring

theorem canonical_forward (he : ∀ i, 0 < e i) (hu : ∀ i, e i ≤ 1)
    (ha : FifthBound (X.fields.form a)) {η : ℝ} {f : SpaceTest} (hf : LocalTest η f) :
    (physicalPair X a e he hu ha hf).F =
      actualScaledReadF X e a f (fun i => ↑((e i)^(-(5:ℝ)))) := by
  funext i
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪(u:H),((X.fields.smear a (fifthTest (he i) f)).act v:H)⟫_ℂ =
    ⟪(u:H),(↑((e i)^(-(5:ℝ))) : ℂ) • ((X.fields.smear a (actualScaleProfile (e i) f)).act v:H)⟫_ℂ
  rw [inner_smul_right,X.fields.sample _ _ (compact_of_local (fifth_local (he i) hf)),
    X.fields.sample _ _ (actualScaleProfile_compact _ (he i) _ (compact_of_local hf)),
    ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun x => by simp only [fifth_profile,mul_assoc])

omit [CompleteSpace H] in
theorem pair_back_unique {h : ∀ i, 0 ≤ e i} (P Q : OriginalLocalPair S e h)
    (eq : P.F = Q.F) : P.G = Q.G := by
  funext i
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪(u:H),(P.G i v:H)⟫_ℂ = ⟪(u:H),(Q.G i v:H)⟫_ℂ
  rw [← P.formal,← Q.formal,eq]

#print axioms XuGap.NativeSchwartz.fifth_profile
#print axioms XuGap.NativeSchwartz.canonical_forward
#print axioms XuGap.NativeSchwartz.pair_back_unique
end XuGap.NativeSchwartz
