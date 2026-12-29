import ObserverBand
import SeaStage

/-! A necessary event-probability bound with no random-basis measurability
hypothesis. The unfiltered signal and its squared norm are averaged on
one measure. The spectral remainder needs only a first moment. -/

noncomputable section
open MeasureTheory Module XuGap.Sprint07 XuGap.Sprint07.Actual
open XuGap.ActualFiniteSU2OverlapU01 XuGap.PositiveHistory
namespace XuGap.ObserverRank
set_option maxHeartbeats 1700000

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
  (A : Set Ω) (D E H : Ω → ℝ)

theorem mean_test (ha : MeasurableSet A) (hd : Integrable D ν)
    (he : Integrable E ν) (hh : Integrable H ν)
    {u r k : ℝ}
    (hg : ∀ ω ∉ A, 2*u * (D ω - E ω) ≤ H ω + u^2 * r)
    (hb : ∀ ω ∈ A, 2*u * (D ω - E ω) ≤ H ω + u^2 * k) :
    2*u * ((∫ ω, D ω ∂ν) - ∫ ω, E ω ∂ν) ≤
      (∫ ω, H ω ∂ν) + u^2 * (r + (k-r) * ν.real A) := by
  let p := A.indicator (fun _ => (1:ℝ))
  have hi : Integrable p ν := (integrable_const _).indicator ha
  have hi' := (integrable_const r).add (hi.const_mul (k-r))
  have hp : (∫ ω, p ω ∂ν) = ν.real A := by
    unfold p
    rw [integral_indicator ha]
    simp
  have h := integral_mono ((hd.sub he).const_mul (2*u)) (hh.add (hi'.const_mul (u^2)))
  simp only [Pi.add_apply,Pi.sub_apply] at h
  have hi2 : Integrable (fun ω => r + (k-r)*p ω) ν := hi'
  have hp' : (∫ ω, r + (k-r) * p ω ∂ν) = r + (k-r) * ν.real A := by
    rw [integral_add (integrable_const r) (hi.const_mul _),integral_const_mul,hp]
    simp
  rw [← hp',← integral_sub hd he,← integral_const_mul,← integral_const_mul,
    ← integral_add hh (hi2.const_mul _)]
  apply h
  intro ω
  by_cases ho : ω ∈ A
  · simpa [p,ho] using hb ω ho
  · simpa [p,ho] using hg ω ho

theorem lower_test {u r k p d h : ℝ} (hu : 0 < u) (hk : r < k)
    (hmean : 2*u*d ≤ h + u^2 * (r + (k-r)*p)) :
    (2*u*d - h - u^2*r)/(u^2*(k-r)) ≤ p := by
  rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hu) (sub_pos.mpr hk))]
  linarith

variable {ι : Type*} [Fintype ι] {n m : ℕ} [NeZero n]
  (U : Ω → Config n) (B : Ω → Fine n →ₗ[ℂ] Fine m)
  (q τ : ℝ) (L : Ω → Fine n →ₗ[ℂ] EuclideanSpace ℂ ι)
  (x : Ω → ι → Fine n)

def failure := {ω | ¬ HiddenGap (U ω) (B ω) q τ}

def signal (ω : Ω) := diagonal (columns (L ω) (x ω))
def cost (ω : Ω) := square (columns (L ω) (x ω))
def outside (ω : Ω) :=
  error (columns (L ω) (x ω)) (restricted (U ω) q τ (L ω) (x ω))

theorem observer_mean
    (hD : Measurable fun ω => (dirac (U ω)).toContinuousLinearMap)
    (hB : Measurable fun ω => (B ω).toContinuousLinearMap)
    (hd : Integrable (signal L x) ν)
    (he : Integrable (outside U q τ L x) ν)
    (hh : Integrable (cost L x) ν) {u : ℝ} (hu : 0 ≤ u) :
    2*u * ((∫ ω, signal L x ω ∂ν) - ∫ ω, outside U q τ L x ω ∂ν) ≤
      (∫ ω, cost L x ω ∂ν) +
        u^2 * (finrank ℂ (Fine m) +
          ((Fintype.card ι:ℝ) - finrank ℂ (Fine m)) * ν.real (failure U B q τ)) := by
  apply mean_test ν _ _ _ _ (measurable_failure q τ U B hD hB) hd he hh
  · intro ω hω
    exact hidden_test (U ω) q τ (B ω) (L ω) (x ω) hu (not_not.mp hω)
  · intro ω _
    exact unconditional_test (U ω) q τ (L ω) (x ω) hu

#print axioms XuGap.ObserverRank.mean_test
#print axioms XuGap.ObserverRank.lower_test
#print axioms XuGap.ObserverRank.observer_mean

end XuGap.ObserverRank
