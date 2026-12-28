import XuGap.ActualFiniteBandUltralimit
import Mathlib.Order.Filter.Finite
noncomputable section
open Filter Topology Set Metric
namespace XuGap
theorem actualUltraLimit_uniformCompact {E : Type*} [MetricSpace E]
    (U : Ultrafilter ℕ) (f : ℕ → E → ℂ) (g : E → ℂ)
    (h : ∀ x, Tendsto (fun i => f i x) (U : Filter ℕ) (𝓝 (g x)))
    (L : ℝ) (hL : 0 ≤ L)
    (hl : ∀ i x y, ‖f i x-f i y‖ ≤ L*dist x y)
    (K : Set E) (hK : IsCompact K) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in (U : Filter ℕ), ∀ x ∈ K, ‖f i x-g x‖ ≤ δ := by
  have hg (x y : E) : ‖g x-g y‖ ≤ L*dist x y :=
    le_of_tendsto ((h x).sub (h y)).norm (Eventually.of_forall fun i => hl i x y)
  let η := δ/(4*(1+L))
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨t,ht,htf,hcover⟩ := hK.finite_cover_balls hη
  have hgood (y : E) : ∀ᶠ i in (U : Filter ℕ), ‖f i y-g y‖ < δ/2 := by
    have hh := (h y).sub (tendsto_const_nhds (x:=g y))
    have hh' : Tendsto (fun i => ‖f i y-g y‖) (U : Filter ℕ) (𝓝 0) := by
      simpa only [sub_self,norm_zero] using hh.norm
    exact hh'.eventually (gt_mem_nhds (by positivity))
  have hfin : ∀ᶠ i in (U : Filter ℕ), ∀ y ∈ htf.toFinset, ‖f i y-g y‖ < δ/2 :=
    (eventually_all_finset htf.toFinset).mpr (fun y _ => hgood y)
  filter_upwards [hfin] with i hi x hx
  obtain ⟨y,hy⟩ := mem_iUnion.mp (hcover hx)
  obtain ⟨hyt,hxy⟩ := mem_iUnion.mp hy
  have hdist : dist x y < η := hxy
  have hh1 := hl i x y
  have hh2 := hg y x
  rw [dist_comm y x] at hh2
  have hmid := hi y (htf.mem_toFinset.mpr hyt)
  have hηL : L*η ≤ δ/4 := by
    dsimp [η]
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 4*(1+L))).2
    nlinarith
  calc
    ‖f i x-g x‖ ≤ ‖f i x-f i y‖+‖f i y-g y‖+‖g y-g x‖ :=
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
        (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _)
    _ ≤ δ := by
      have hx1 := hh1.trans ((mul_le_mul_of_nonneg_left hdist.le hL).trans hηL)
      have hx2 := hh2.trans ((mul_le_mul_of_nonneg_left hdist.le hL).trans hηL)
      linarith

#print axioms XuGap.actualUltraLimit_uniformCompact
open MeasureTheory in
theorem actualUltraLimit_integral {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (U : Ultrafilter ℕ) (f : ℕ → E → ℂ) (g : E → ℂ) (μ : Measure E)
    [IsProbabilityMeasure μ]
    (h : ∀ x, Tendsto (fun i => f i x) (U : Filter ℕ) (𝓝 (g x)))
    (L M : ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hl : ∀ i x y, ‖f i x-f i y‖ ≤ L*dist x y)
    (hb : ∀ i x, ‖f i x‖ ≤ M)
    (hf : ∀ i, Integrable (f i) μ) (hg : Integrable g μ)
    (htight : ∀ δ : ℝ, 0 < δ → ∃ K : Set E, IsCompact K ∧ μ.real Kᶜ ≤ δ) :
    Tendsto (fun i => ∫ x, f i x ∂μ) (U : Filter ℕ) (𝓝 (∫ x, g x ∂μ)) := by
  have hgb (x : E) : ‖g x‖ ≤ M := le_of_tendsto (h x).norm (Eventually.of_forall fun i => hb i x)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let δ := ε/4
  let a := ε/(8*(1+M))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨K,hK,hμ⟩ := htight a ha
  have hK' : MeasurableSet Kᶜ := hK.isClosed.measurableSet.compl
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [actualUltraLimit_uniformCompact U f g h L hL hl K hK hδ] with i hi
  rw [dist_zero_right,Real.norm_of_nonneg (norm_nonneg _),← integral_sub (hf i) hg]
  let b : E → ℝ := fun x => δ + Kᶜ.indicator (fun _ => 2*M) x
  have hiB : Integrable b μ := (integrable_const δ).add ((integrable_const (2*M)).indicator hK')
  have hbound : ‖∫ x, f i x-g x ∂μ‖ ≤ ∫ x,b x ∂μ := by
    apply norm_integral_le_of_norm_le hiB
    filter_upwards with x
    by_cases hx : x ∈ K
    · simpa [b,Set.indicator_of_not_mem (show x ∉ Kᶜ from by simpa using hx)] using hi x hx
    · have h1 := (norm_sub_le (f i x) (g x)).trans (add_le_add (hb i x) (hgb x))
      have hx' : x ∈ Kᶜ := hx
      simp only [b,Set.indicator_of_mem hx']
      linarith
  have hbInt : (∫ x,b x ∂μ) = δ+μ.real Kᶜ*(2*M) := by
    unfold b
    rw [integral_add (integrable_const δ) ((integrable_const (2*M)).indicator hK'),
      integral_indicator hK',integral_const,integral_const]
    simp [Measure.real,measure_univ,Measure.restrict_apply hK']
  have haM : a*(2*M) ≤ ε/4 := by
    dsimp [a]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (by positivity : 0 < 8*(1+M))).2
    nlinarith
  rw [hbInt] at hbound
  have hbound' := hbound.trans (add_le_add_left
    ((mul_le_mul_of_nonneg_right hμ (by positivity)).trans haM) δ)
  dsimp [δ] at hbound'
  linarith

#print axioms XuGap.actualUltraLimit_integral
end XuGap
