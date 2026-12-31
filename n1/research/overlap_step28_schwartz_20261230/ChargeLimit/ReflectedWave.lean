import ChargeLimit.TimeReflection
import ChargeLimit.CutoffMoment

/-! At finite cutoff reflection is ordinary test conjugation on the
Minkowski side. A time translation is an exponential multiplier. -/
noncomputable section
open Paper Complex MeasureTheory Filter FourierTransform
open scoped Real ComplexConjugate FourierTransform
namespace ChargeLimit.Tubes
open Physical Ordered
variable {f : Test} {s : ℝ}

lemma integralWave_reflect (hs : 0 < s) (hf : HasCompactSupport (⇑f)) :
    integralWave hs (reflect_compact hf) = reversed (integralWave hs hf) := by
  ext p
  rw [reversed_apply,integralWave_apply,integralWave_apply,← integral_conj,
    ← theta.measurePreserving.integral_comp theta.toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [reflect_apply,phase_reflect,cap_neg,← exp_conj]

lemma waveTest_reflect (n : ℕ) (hf : HasCompactSupport (⇑f)) :
    waveTest n (reflect_compact hf) = mirror (waveTest n hf) := by
  rw [waveTest,integralWave_reflect,reversed_fourier]
  rfl

def tick (t : ℝ) : X := EuclideanSpace.single 3 t

@[simp] lemma tick_time (t : ℝ) : tick t 3 = t := by simp [tick]
@[simp] lemma tick_space (t : ℝ) (i : Fin 3) : tick t i.castSucc = 0 := by
  simp [tick,show i.castSucc ≠ 3 from Fin.castSucc_ne_last i]

def advance (t : ℝ) (f : Test) := shiftBy (tick t) f

lemma advance_apply (t : ℝ) (f : Test) (x : X) : advance t f x = f (x - tick t) := rfl

lemma advance_compact (t : ℝ) (hf : HasCompactSupport (⇑f)) :
    HasCompactSupport (⇑(advance t f)) :=
  hf.comp_homeomorph (Homeomorph.subRight (tick t))

lemma advance_support {t : ℝ} {x : X} (hx : x ∈ tsupport (advance t f)) :
    x - tick t ∈ tsupport f :=
  tsupport_comp_subset_preimage f (continuous_id.sub continuous_const) hx

lemma phase_advance (t : ℝ) (x p : X) :
    singlePhase (tick t + x) p = 2*π*t*p 3 + singlePhase x p := by
  simp [phase_split]
  ring

lemma integralWave_advance (t : ℝ) (hs : 0 < s) (hf : HasCompactSupport (⇑f)) (p : X) :
    integralWave hs (advance_compact t hf) p =
    exp (2*π*t*p 3) * integralWave hs hf p := by
  rw [integralWave_apply,integralWave_apply,← integral_const_mul,
    ← integral_add_left_eq_self _ (tick t)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [advance_apply,add_sub_cancel_left,phase_advance,exp_add]
  ring

end ChargeLimit.Tubes
