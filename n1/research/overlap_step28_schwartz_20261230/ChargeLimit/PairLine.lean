import ChargeLimit.LineTest
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The spacetime test pairing is the pairing of the original test
against the line average. All test pairings here are bilinear. -/
noncomputable section
open MeasureTheory Filter
open scoped ContDiff
namespace ChargeLimit.Spectrum

variable (v : X) (k : Test) {g : ℝ → ℂ} {F : X → ℂ} {C : ℝ}

def line (F : X → ℂ) (g : ℝ → ℂ) (a : X) :=
  ∫ t, g t * F (a + t • v)

lemma continuous_line (hg : Envelope g) (hf : Continuous F) (hb : ∀ x, ‖F x‖ ≤ C) :
    Continuous (line v F g) := by
  refine continuous_of_dominated (F:=fun a t => g t * F (a + t • v))
    (fun _ => (hg.cont.mul (hf.comp (by fun_prop))).aestronglyMeasurable)
    ?_ (hg.int.norm.mul_const C) ?_
  · exact fun _ => Eventually.of_forall fun t => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · exact Eventually.of_forall fun t => continuous_const.mul (hf.comp (by fun_prop))

lemma pairable (hg : Envelope g) :
    Integrable (fun z : ℝ × X => g z.1 * k (z.2 - z.1 • v)) (volume.prod volume) := by
  have hc : Continuous (fun z : ℝ × X => g z.1 * k (z.2 - z.1 • v)) :=
    (hg.cont.comp continuous_fst).mul (k.continuous.comp (by fun_prop))
  refine (integrable_prod_iff hc.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact Eventually.of_forall fun t => (shiftBy (t • v) k).integrable.const_mul (g t)
  · simp only [norm_mul,integral_const_mul,
      integral_sub_right_eq_self (fun x => ‖k x‖)]
    exact hg.int.norm.mul_const _

lemma integrable_factor {A : Type} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] [SecondCountableTopology A] {μ : Measure A} {f : A → ℂ}
    (hi : Integrable f μ) {x : A → X} (hx : Continuous x)
    (hf : Continuous F) (hb : ∀ a, ‖F a‖ ≤ C) :
    Integrable (fun z => f z * F (x z)) μ := by
  refine (hi.norm.mul_const C).mono'
    (hi.aestronglyMeasurable.mul (hf.comp hx).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun z => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)

theorem pair_line (hg : Envelope g) (hf : Continuous F) (hb : ∀ x, ‖F x‖ ≤ C) :
    (∫ x, lineTest v k hg x * F x) = ∫ a, k a * line v F g a := by
  have h₁ := integrable_factor (pairable v k hg) continuous_snd hf hb
  have h₂ := integrable_factor (hg.int.mul_prod (k.integrable (μ:=volume)))
    (show Continuous fun z : ℝ × X => z.2 + z.1 • v by fun_prop) hf hb
  simp only [lineTest_apply,line,← integral_mul_const,← integral_const_mul]
  calc
    _ = ∫ t, ∫ x, g t * k (x - t • v) * F x := (integral_integral_swap h₁).symm
    _ = ∫ t, ∫ a, g t * k a * F (a + t • v) := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only
      rw [← integral_add_right_eq_self (fun x => g t * k (x-t • v) * F x) (t • v)]
      simp only [add_sub_cancel_right]
    _ = _ := by
      refine (integral_integral_swap h₂).trans ?_
      exact integral_congr_ae (Eventually.of_forall fun a => integral_congr_ae
        (Eventually.of_forall fun t => by dsimp; ring))

lemma separate (hg : Envelope g) (hf : Continuous F) (hb : ∀ x, ‖F x‖ ≤ C)
    (h : ∀ k, (∫ x, lineTest v k hg x * F x) = 0) (a : X) :
    line v F g a = 0 := by
  have hc := continuous_line v hg hf hb
  have he : line v F g =ᵐ[volume] (fun _ => 0) := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hc.locallyIntegrable
    intro f hd hs
    let k : Test := (hs.comp_left (g:=Complex.ofReal) (by simp)).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hd)
    simp_rw [Complex.real_smul]
    exact (pair_line v k hg hf hb).symm.trans (h k)
  exact congrFun (MeasureTheory.Measure.eq_of_ae_eq he hc continuous_const) a

end ChargeLimit.Spectrum
