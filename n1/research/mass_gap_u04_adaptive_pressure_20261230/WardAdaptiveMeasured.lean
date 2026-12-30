import XuGap.WardAdaptiveSecond
import XuGap.WardAdaptiveApply

/-!
# All effective-count moments on the physical positive probability
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.Measured.Sea
open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01
open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable (r : XuGap.ActualU1FiniteRegulator) (m : ℝ) (p k : ℕ) {b : ℝ}

def softPower (b : ℝ) (U : r.gaugeConfig) := count (kernel U m) p b ^ k

theorem softPower_int (hm : 0 < m) (hb : 0 < b) :
    Integrable (softPower r m p k b) (law r m) := by
  letI : IsProbabilityMeasure (law r m) := normalized _ _ r.geometry.even hm
  let n := r.geometry.n
  let A := fun U : Config n => orderedMatrix (majoranaExtension U m)
  have hA : Continuous A := by
    apply continuous_matrix
    intro i j
    change Continuous fun U : Config n =>
      majoranaExtension U m ((slotOrder n).symm i) ((slotOrder n).symm j)
    exact (continuous_apply _).comp ((continuous_apply _).comp (majoranaExtension_continuous m))
  have hc : Continuous fun U => count (A U) p b ^ k := (count_continuous hA p hb).pow _
  have hi := hc.integrable_of_hasCompactSupport (μ := law r m) (HasCompactSupport.of_compactSpace _)
  refine hi.congr ?_
  filter_upwards [admitted r.beta m r.geometry.even] with U hu
  simp only [A,n,softPower,kernel,majoranaExtension_eq_actual r.beta m U
    (actual_slack_admitted r.beta U hu)]

theorem softPower_moment (hm : 0 < m) (hp : 0 < p) (hb : 0 < b)
    {C : ℝ} (hc : 0 ≤ C) (hC : ((k*(4*p)).factorial:ℝ) ≤ C^(4*p)) :
    (∫ U, softPower r m p k b U ∂law r m) ≤
      C * mass r.beta m p (k*(4*p)) b r.geometry.n / total r.geometry.n r.beta m := by
  refine (compare_law r m p _ b hm hp (softPower_int r m p k hm hb)
    (fun U => pow_nonneg (count_range _ _ _ hb).1 _) ?_).2
  intro U hu
  rw [← zero_pressure r.beta U m hu hp]
  exact effective_moment _ _ hp hb k hc hC

theorem soft_second (hm : 0 < m) (hb : 0 < b) :
    (∫ U, softPower r m 2 2 b U ∂law r m) ≤ 47 * WardDefect.ratio r m 2 b := by
  rw [WardDefect.ratio,← mul_div_assoc]
  refine (compare_law r m 2 _ b hm (by decide) (softPower_int r m 2 2 hm hb)
    (fun _ => sq_nonneg _) ?_).2
  intro U hu
  rw [← zero_pressure r.beta U m hu (show 0 < 2 by decide)]
  exact effective_second _ hb

theorem from_probabilities (hm : 0 < m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    {J : ℕ} {A C : ℝ} (he : EndAt (slotCount r.geometry.n) m b J)
    (hf : Flat r.beta m A C b r.geometry.n) :
    (∫ U, softPower r m 2 2 b U ∂law r m) ≤ 47 * price r m C b J :=
  (soft_second r m hm hb).trans
    (mul_le_mul_of_nonneg_left (pay_ratio r m hm hu hb hs he hf) (by norm_num))

#print axioms XuGap.WardAdaptive.softPower
#print axioms XuGap.WardAdaptive.softPower_int
#print axioms XuGap.WardAdaptive.softPower_moment
#print axioms XuGap.WardAdaptive.soft_second
#print axioms XuGap.WardAdaptive.from_probabilities

end XuGap.WardAdaptive
