import XuGap.OneLink

/-!
# Separate integrability at the collar boundary

Even if the insertion is only regular on the open Wilson sign ball,
the collar-force term and the weighted insertion variation separately
extend as continuous integrable functions by their literal zero values.
-/

noncomputable section
open Matrix Filter Topology MeasureTheory
open scoped Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

variable {n : ℕ} [NeZero n] {l : Link n} {a : Fin 3}

def linkWeight (β : ℝ) (U : Config n) : ℂ :=
  (ActualFiniteSU2OverlapU01.gaugeDensity β U : ℂ)

def LinkC1 (l : Link n) (a : Fin 3) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Config n → E) : Prop :=
  ∀ p, signBall (oneLinkPath l a p) → PathC1 (fun z => f (oneLinkPath l a z)) p

theorem linkWeight_speed_zero (l : Link n) (a : Fin 3) (β : ℝ)
    (U : Config n) (hz : linkWeight β U = 0) : linkAction l a (linkWeight β) U = 0 := by
  apply pathWeight_stationary (U := oneLinkPath l a) (p := (0,U)) β
  change linkWeight β (oneLinkPath l a (0,U)) = 0
  rwa [oneLink_zero]

theorem linkAction_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Config n → E} (hf : LinkC1 l a f) {U : Config n} (h : signBall U) :
    ContinuousAt (linkAction l a f) U := by
  have he : signBall (oneLinkPath l a (0,U)) := by rwa [oneLink_zero]
  exact ((hf (0,U) he).speed.comp (f := fun V => (0,V))
    (continuousAt_const.prodMk_nhds continuousAt_id))

theorem linkValue_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Config n → E} (hf : LinkC1 l a f) {U : Config n} (h : signBall U) :
    ContinuousAt f U := by
  have he : signBall (oneLinkPath l a (0,U)) := by rwa [oneLink_zero]
  have hc := ((hf (0,U) he).value.comp (f := fun V => (0,V))
    (continuousAt_const.prodMk_nhds continuousAt_id))
  simpa only [Function.comp_def,oneLink_zero] using hc

theorem linkWeight_C1 (l : Link n) (a : Fin 3) (β : ℝ) :
    LinkC1 l a (linkWeight β) :=
  fun _ _ => (oneLink_regular l a).weight β

theorem linkWeight_locally_zero (l : Link n) (a : Fin 3) (β : ℝ)
    {U : Config n} (h : ¬ signBall U) : ∀ᶠ V in 𝓝 U, linkWeight β V = 0 := by
  have he : ¬ signBall (oneLinkPath l a (0,U)) := by rwa [oneLink_zero]
  have hc : ContinuousAt (fun V : Config n => ((0:ℝ),V)) U :=
    continuousAt_const.prodMk_nhds continuousAt_id
  filter_upwards [hc.eventually ((oneLink_regular l a).vanish_off β he)] with V hV
  simpa only [linkWeight,oneLink_zero,Complex.ofReal_eq_zero] using hV

theorem linkWeight_continuous_mul (l : Link n) (a : Fin 3) (β : ℝ)
    {f : Config n → ℂ} (h : ∀ U, signBall U → ContinuousAt f U) :
    Continuous (fun U => linkWeight β U * f U) ∧
      Continuous (fun U => linkAction l a (linkWeight β) U * f U) := by
  rw [continuous_iff_continuousAt,continuous_iff_continuousAt,← forall_and]
  intro U
  by_cases hu : signBall U
  · exact ⟨(linkValue_continuous (linkWeight_C1 l a β) hu).mul (h U hu),
      (linkAction_continuous (linkWeight_C1 l a β) hu).mul (h U hu)⟩
  have hz := linkWeight_locally_zero l a β hu
  constructor
  · apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [hz] with V hV
    rw [hV,zero_mul]
  · apply (continuousAt_const (y := (0:ℂ))).congr
    filter_upwards [hz] with V hV
    rw [linkWeight_speed_zero l a β V hV,zero_mul]

end XuGap

#print axioms XuGap.linkWeight_speed_zero
#print axioms XuGap.linkAction_continuous
#print axioms XuGap.linkValue_continuous
#print axioms XuGap.linkWeight_C1
#print axioms XuGap.linkWeight_locally_zero
#print axioms XuGap.linkWeight_continuous_mul
