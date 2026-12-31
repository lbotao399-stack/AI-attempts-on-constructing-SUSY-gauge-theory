import ChargeLimit.TailFamily
import SchwartzKernel.Kernel

/-! Integrating a family of plane waves times a Schwartz function.
The bound is polynomial in the modulation parameter, uniformly with
respect to each fixed Schwartz seminorm. -/
noncomputable section
open Filter MeasureTheory SchwartzKernel Complex
open scoped ContDiff SchwartzMap InnerProductSpace Topology FourierTransform
namespace ChargeLimit.Tubes

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]

def modulate (φ : 𝓢(V,ℂ)) (a : V) := atom φ (0,a)

lemma modulate_apply (φ : 𝓢(V,ℂ)) (a x : V) :
    modulate φ a x = φ x * wave a x := by
  simp only [modulate,atom_apply,sub_zero]

lemma modulate_growth (φ : 𝓢(V,ℂ)) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, sn m (modulate φ a) ≤ C * (1+‖a‖)^m := by
  obtain ⟨C,hC,h⟩ := atom_bound φ m
  exact ⟨C,hC,fun a => by simpa [wt,modulate] using h (0,a)⟩

variable [FiniteDimensional ℝ V]

lemma continuous_modulate (φ : 𝓢(V,ℂ)) : Continuous (modulate φ) := by
  haveI : ProperSpace V := FiniteDimensional.proper_real V
  apply continuous_decay
  · intro n
    have hs : ContDiff ℝ ∞ (fun z : V × V => φ z.2 * wave z.1 z.2) :=
      ((φ.smooth ⊤).comp contDiff_snd).mul contDiff_wave_uncurried
    simp only [jetAt,show ∀ a, ⇑(modulate φ a) = fun x => φ x * wave a x from
      fun a => funext (modulate_apply φ a)]
    exact slice_continuous _ hs n
  · intro a k n
    obtain ⟨C,hC,h⟩ := modulate_growth φ (max k n)
    refine ⟨C * (1+(‖a‖+1))^(max k n),?_⟩
    filter_upwards [(continuous_norm.continuousAt (x:=a)).eventually_lt
      continuousAt_const (lt_add_one _)] with b hb x
    exact (le_sn (le_max_left _ _) (le_max_right _ _) _ x).trans
      ((h b).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by gcongr) _) hC))

variable [MeasurableSpace A] [BorelSpace A] [FiniteDimensional ℝ A]

lemma integrable_weight (f : 𝓢(A,ℂ)) (L : A →L[ℝ] V) (m : ℕ) :
    Integrable (fun a => ‖f a‖ * (1+‖L a‖)^m) := by
  have hi := (f.integrable.norm.add (f.integrable_pow_mul volume m)).mul_const ((1+‖L‖)^m)
  refine hi.mono' (by fun_prop) (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  change _ ≤ (‖f a‖ + ‖a‖^m * ‖f a‖) * (1+‖L‖)^m
  rcases le_total ‖a‖ 1 with ha|ha
  · have hl := (L.le_opNorm a).trans (mul_le_of_le_one_right (norm_nonneg _) ha)
    exact mul_le_mul (le_add_of_nonneg_right (by positivity))
      (pow_le_pow_left₀ (by positivity) (by gcongr) m) (by positivity) (by positivity)
  · have hl : 1+‖L a‖ ≤ ‖a‖ * (1+‖L‖) := by nlinarith [L.le_opNorm a]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl m)
      (norm_nonneg (f a))).trans ?_
    rw [mul_pow,← mul_assoc,mul_comm ‖f a‖]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) (by positivity)

lemma integrable_modulate (φ : 𝓢(V,ℂ)) (f : 𝓢(A,ℂ)) (L : A →L[ℝ] V) (m : ℕ) :
    Integrable (fun a => sn m (f a • modulate φ (L a))) := by
  obtain ⟨C,_,h⟩ := modulate_growth φ m
  have hc := (continuous_sn m).comp (f.continuous.smul ((continuous_modulate φ).comp L.continuous))
  refine ((integrable_weight f L m).const_mul C).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun a => ?_)
  rw [Real.norm_of_nonneg (sn_nonneg _ _),map_smul_eq_mul,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

end ChargeLimit.Tubes
