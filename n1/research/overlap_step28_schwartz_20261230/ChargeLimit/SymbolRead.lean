import ChargeLimit.Wave
import ChargeLimit.Total

/-! Identification of any nonzero smeared character with the
signed Fourier multiplier in the target. The integral in operator
norm is taken only after multiplication by a compact smearing. -/
noncomputable section
open Paper Filter MeasureTheory WeakDual Complex
open scoped Topology InnerProductSpace
namespace ChargeLimit.Spectral.Rep
open Physical
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (R : Rep H)

def eval (v : H) : R.algebra →L[ℂ] H :=
  (ContinuousLinearMap.apply ℂ H v).comp R.algebra.toSubalgebra.toSubmodule.subtypeL

lemma eval_apply (v : H) (b : R.algebra) : R.eval v b = b.val v := rfl

lemma translated_norm (x : X) (b : R.algebra) : ‖R.unitary x * b‖ ≤ ‖b‖ := by
  change ‖R.op x * b.val‖ ≤ ‖b.val‖
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖R.U x (b.val v)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact b.val.le_opNorm v

lemma translated_integrable (f : Test) {g : Test} (hg : HasCompactSupport (⇑g)) :
    Integrable fun x => f x • (R.unitary x * R.A g) := by
  obtain ⟨n,hn⟩ := supported.exists hg
  have ht : Continuous fun x => R.unitary x * R.A g := by
    simp_rw [← R.translate]
    exact R.A.continuous.comp (continuous_shiftBy (r:=n) hn)
  haveI : SecondCountableTopologyEither X R.algebra := ⟨Or.inl inferInstance⟩
  refine (f.integrable.norm.mul_const ‖R.A g‖).mono'
    (f.continuous.smul ht).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (R.translated_norm x _) (norm_nonneg _)

lemma smoothed_integral (f : Test) {g : Test} (hg : HasCompactSupport (⇑g)) :
    (∫ x, f x • (R.unitary x * R.A g)) = R.A f * R.A g := by
  apply Subtype.ext
  apply ContinuousLinearMap.ext
  intro v
  change R.eval v _ = (R.A f).val ((R.A g).val v)
  rw [← (R.eval v).integral_comp_comm (R.translated_integrable f hg),A_apply]
  rfl

lemma symbol {φ : R.Character} {p : Fin 4 → ℝ} (hw : R.Wave φ p)
    {g : Test} (hg : HasCompactSupport (⇑g)) (hn : φ (R.A g) ≠ 0) (f : Test) :
    φ (R.A f) = ∫ x : X, exp (I * lorentzForm p x) * f x := by
  apply mul_right_cancel₀ hn
  rw [← map_mul,← R.smoothed_integral f hg,← integral_mul_const]
  change φ.val (∫ x, f x • (R.unitary x * R.A g)) = _
  refine (ContinuousLinearMap.integral_comp_comm φ.val (R.translated_integrable f hg)).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with x
  change φ (f x • (R.unitary x * R.A g)) = _
  rw [map_smul,map_mul,hw,smul_eq_mul]
  ring

lemma detect {φ : R.Character} {f : Test} (hn : φ (R.A f) ≠ 0) :
    ∃ g : Test, HasCompactSupport (⇑g) ∧ φ (R.A g) ≠ 0 := by
  have hv : Tendsto (fun n => φ (R.A (cut n f))) atTop (𝓝 (φ (R.A f))) :=
    (φ.val.continuous.tendsto _).comp ((R.A.continuous.tendsto _).comp (cut_tendsto f))
  obtain ⟨n,he⟩ := (hv.eventually (isOpen_ne.mem_nhds hn)).exists
  exact ⟨cut n f,(isCompact_closedBall (0:X) _).of_isClosed_subset
    (isClosed_tsupport _) (cut_support n f),he⟩

end ChargeLimit.Spectral.Rep
