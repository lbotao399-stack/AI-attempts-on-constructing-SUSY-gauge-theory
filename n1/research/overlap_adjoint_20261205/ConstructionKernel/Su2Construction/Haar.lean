import Su2Construction.Domain
import Su2Construction.Polynomial

/-! Every order and every real mass. Differentiate the complete unnormalized
integrand. Regularity of spectators and rows is only used on the closed support. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure

open Measured

variable (r : FixedRegulator) (R : LinkRotation r.geometry.n) (m : ℝ)
    {k : ℕ} (f : r.gaugeConfig → Fin k → r.slots → ℂ) (c : r.gaugeConfig → ℂ)

theorem dead_hit (U : r.gaugeConfig) (h : gaugeDensity r.beta U = 0) :
    movingWord r.beta m f c U = 0 ∧ movingHit R r.beta m f c U = 0 := by
  have he : gaugeFactor r.beta U = 0 := by simp [gaugeFactor,h]
  simp only [movingWord,movingHit,factor_zero R r.beta U h,he,zero_mul,mul_zero,zero_add,and_self]

theorem moving_derivative (U : r.gaugeConfig)
    (hf : ∀ i j, Along R.flow (fun V => f V i j) U)
    (hc : Along R.flow c U) (h : ‖slack (wilsonH U)‖ < 1) :
    Along R.flow (movingWord r.beta m f c) U ∧
    HasDerivAt (fun t => movingWord r.beta m f c (R.flow.move t U))
      (movingHit R r.beta m f c U) 0 := by
  have ha := along_majorana R U h m
  have hw : Along R.flow (fun V => fieldWord V m k (f V)) U :=
    along_word (A := fun V => orderedMatrix (majoranaMatrix V m))
      (f := fun V => orderRows (f V)) (fun i j => ha.entry _ _) (fun i j => hf i _)
  have hd := hit_word
    (A := fun t => orderedMatrix (majoranaMatrix (R.flow.move t U) m))
    (dA := orderedMatrix (matrixHit R m U))
    (f := fun t => orderRows (f (R.flow.move t U))) (df := orderRows (rowHit R f U))
    (fun i j => (ha.entry _ _).at_zero) (fun i j => (hf i _).at_zero)
  have hg := along_factor R r.beta U
  refine ⟨hc.times (hg.times hw),?_⟩
  have he := hc.at_zero.mul (hg.at_zero.mul hd)
  simp only [R.flow.zero] at he
  exact he

variable (hf : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0},
      ∀ i j, Along R.flow (fun V => f V i j) U)
    (hc : ∀ U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0},
      Along R.flow c U)
include hf hc

theorem supported_derivative (U : r.gaugeConfig) :
    Along R.flow (movingWord r.beta m f c) U ∧
    HasDerivAt (fun t => movingWord r.beta m f c (R.flow.move t U))
      (movingHit R r.beta m f c U) 0 := by
  by_cases h : U ∈ closure {V : r.gaugeConfig | gaugeDensity r.beta V ≠ 0}
  · exact moving_derivative r R m f c U (hf U h) (hc U h)
      ((closed_slack r U h).trans_lt (by norm_num))
  · have hz : ∀ᶠ V in 𝓝 U, gaugeDensity r.beta V = 0 := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with V hv
      exact not_not.mp fun hn => hv (subset_closure hn)
    have he : (fun _ => (0:ℂ)) =ᶠ[𝓝 U] movingWord r.beta m f c :=
      hz.mono fun V hv => (dead_hit r R m f c V hv).1.symm
    refine ⟨along_congr (along_const _) he,?_⟩
    have ht : Tendsto (fun t => R.flow.move t U) (𝓝 0) (𝓝 U) := by
      simpa only [ContinuousAt,R.flow.zero] using (R.flow.path U).continuousAt (x := 0)
    rw [(dead_hit r R m f c U hz.self_of_nhds).2]
    exact (hasDerivAt_const _ (0:ℂ)).congr_of_eventuallyEq (he.symm.comp_tendsto ht)

theorem haar_undivided :
    Continuous (movingWord r.beta m f c) ∧
    Continuous (movingHit R r.beta m f c) ∧
    Integrable (movingWord r.beta m f c) (linkMeasure r.geometry.n) ∧
    Integrable (movingHit R r.beta m f c) (linkMeasure r.geometry.n) ∧
    (∫ U, movingHit R r.beta m f c U ∂linkMeasure r.geometry.n) = 0 := by
  letI := links_probability r.geometry.n
  have H := supported_derivative r R m f c hf hc
  have h : Continuous (movingWord r.beta m f c) :=
    continuous_iff_continuousAt.mpr fun U => (H U).1.1
  have hd : Continuous (movingHit R r.beta m f c) := by
    have he : velocity R.flow (movingWord r.beta m f c) = movingHit R r.beta m f c :=
      funext fun U => (H U).2.deriv
    rw [← he]
    exact continuous_iff_continuousAt.mpr fun U => (H U).1.2.1
  exact ⟨h,hd,h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    hd.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    original_haar_ward R.g R.shift _ _ h hd (fun U => (H U).2)⟩

theorem haar_normalized (S : Set r.gaugeConfig) (hS : ∀ U, gaugeDensity r.beta U ≠ 0 → U ∈ S) :
    (∫ U in S, movingHit R r.beta m f c U /
      denominator (n := r.geometry.n) r.beta m ∂linkMeasure r.geometry.n) = 0 := by
  rw [integral_div,setIntegral_eq_integral_of_forall_compl_eq_zero,
    (haar_undivided r R m f c hf hc).2.2.2.2,zero_div]
  intro U h
  exact (dead_hit r R m f c U (not_not.mp fun ha => h (hS U ha))).2

end XuGap.Su2Construction
end
