import XuGap.Sprint19TiltedPrice

/-!
# The integrable quadratic range on a common history

The exponent may approach one half from below in native energy units.
There is no density ratio hypothesis or change of the signed normalization.
-/

noncomputable section
namespace XuGap.Sprint19.History
open Real MeasureTheory

variable {I Ω E : Type*} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : History I Ω} {A P : Chart I} {a b M N L B : ℝ} {F G : Ω → E}

theorem integrable_damped (ha : 0 < a) (hb : 0 < b)
    (mf : AEStronglyMeasurable F H.base)
    (hf : ∀ᵐ z ∂H.base, A.weight (a - b) (H.coord z) * ‖F z‖ ≤ M) :
    Integrable (fun z => H.density A a z • F z) H.base := by
  have hi : Integrable (H.density A b) H.base := (H.pull (A.pdf_integrable hb)).1
  have hm : Measurable (H.density A a) :=
    (A.continuous_pdf a).measurable.comp H.marginal.measurable
  refine (hi.const_mul ((√(a / b)) ^ Fintype.card I * M)).mono'
    (hm.aestronglyMeasurable.smul mf) ?_
  filter_upwards [hf] with z hz
  rw [norm_smul, Real.norm_of_nonneg (H.positive A ha z).le, density, A.damp_identity ha hb,
    mul_assoc, mul_assoc, mul_assoc]
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz (H.positive A hb z).le) (by positivity)

theorem scaled_point (A P : Chart I) (ha : 0 < a) (hb : 0 < b) (x : I → ℝ)
    (f g : E) :
    ‖A.pdf a x • f - P.pdf a x • g‖ = (√(a / b)) ^ Fintype.card I *
      ‖A.pdf b x • (A.weight (a - b) x • f) - P.pdf b x • (P.weight (a - b) x • g)‖ := by
  rw [A.damp_identity ha hb, P.damp_identity ha hb, ← smul_smul, ← smul_smul,
    ← smul_smul, ← smul_smul, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Measure disagreements with the native tilted probabilities. Off them,
bound the difference of the complete signed maps after one shared pullback. -/
theorem weighted_read (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (hL : |log (A.mass b) - log (P.mass b)| ≤ L)
    (hB : A.divergence P b ≤ B)
    (mf : AEStronglyMeasurable F H.base) (mg : AEStronglyMeasurable G H.base)
    (hf : ∀ᵐ z ∂H.base, A.weight (a - b) (H.coord z) * ‖F z‖ ≤ M)
    (hg : ∀ᵐ z ∂H.base, P.weight (a - b) (H.coord z) * ‖G z‖ ≤ M)
    {D : Set Ω} (hd : MeasurableSet D)
    (diff : ∀ᵐ z ∂H.base, z ∉ D →
      min (A.weight (a - b) (H.coord z)) (P.weight (a - b) (H.coord z)) * ‖F z - G z‖ ≤ N) :
    ‖H.read A a F - H.read P a G‖ ≤ (√(a / b)) ^ Fintype.card I *
      (M * (a / b * √B) + (M * ((a - b) / b) * L + N) +
        M * (H.massOn A b D + H.massOn P b D)) := by
  let p := H.density A b
  let q := H.density P b
  let T := (√(a / b)) ^ Fintype.card I
  let R := M * ((a - b) / b) * L + N
  have ht : 0 ≤ T := by unfold T; positivity
  have hl := (abs_nonneg _).trans hL
  have hs := sub_nonneg.mpr hba
  have hr : 0 ≤ R := by unfold R; positivity
  have hp : Integrable p H.base := (H.pull (A.pdf_integrable hb)).1
  have hq : Integrable q H.base := (H.pull (P.pdf_integrable hb)).1
  have he : Integrable (fun z => |p z - q z|) H.base := (hp.sub hq).abs
  have he' := (he.const_mul (a / b)).const_mul M
  have hu : Integrable (fun z => D.indicator p z + D.indicator q z) H.base :=
    (hp.indicator hd).add (hq.indicator hd)
  have hmain : Integrable (fun z => M * (a / b * |p z - q z|) + R * p z) H.base :=
    he'.add (hp.const_mul R)
  have iF := integrable_damped ha hb mf hf
  have iG := integrable_damped ha hb mg hg
  unfold read
  rw [← integral_sub iF iG]
  refine (norm_integral_le_integral_norm _).trans ?_
  have bound : (∫ z, ‖H.density A a z • F z - H.density P a z • G z‖ ∂H.base) ≤
      ∫ z, T * (M * (a / b * |p z - q z|) + R * p z +
        M * (D.indicator p z + D.indicator q z)) ∂H.base := by
    refine integral_mono_ae (iF.sub iG).norm ((hmain.add (hu.const_mul M)).const_mul T) ?_
    filter_upwards [hf, hg, diff] with z hz hz' hu'
    rw [density, density, scaled_point A P ha hb]
    apply mul_le_mul_of_nonneg_left _ ht
    by_cases hd' : z ∈ D
    · rw [Set.indicator_of_mem hd', Set.indicator_of_mem hd']
      have hp' : 0 < p z := H.positive A hb z
      have hq' : 0 < q z := H.positive P hb z
      refine (norm_sub_le _ _).trans (le_add_of_nonneg_of_le (by positivity) ?_)
      have hw : 0 < A.weight (a - b) (H.coord z) := exp_pos _
      have hw' : 0 < P.weight (a - b) (H.coord z) := exp_pos _
      rw [norm_smul, norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (A.pdf_pos hb (H.coord z)).le,
        Real.norm_of_nonneg (P.pdf_pos hb (H.coord z)).le, Real.norm_of_nonneg hw.le, Real.norm_of_nonneg hw'.le,
        mul_comm M, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hz hp'.le)
        (mul_le_mul_of_nonneg_left hz' hq'.le)
    · rw [Set.indicator_of_not_mem hd', Set.indicator_of_not_mem hd', add_zero, mul_zero, add_zero]
      exact A.damp_price P hb hba hL _ hN hz hz' (hu' hd')
  refine bound.trans ?_
  rw [integral_const_mul, integral_add hmain (hu.const_mul M),
    integral_add he' (hp.const_mul R), integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add (hp.indicator hd) (hq.indicator hd),
    show (∫ z, p z ∂H.base) = 1 from H.normalized A hb, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_right
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.l1_price A P hb hB) (div_pos ha hb).le) hM) _) _) ht

end XuGap.Sprint19.History

#print axioms XuGap.Sprint19.History.integrable_damped
#print axioms XuGap.Sprint19.History.scaled_point
#print axioms XuGap.Sprint19.History.weighted_read
