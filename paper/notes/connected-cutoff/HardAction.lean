import Retuned
import GramWeight

/-!
# Sharp endpoints for smooth real-trace plaquette actions

The endpoint uses Wilson parameter zero. All action dependence belongs to
the regulator. An auxiliary smooth plateau certifies integrability and the
nonzero vacuum. The comparison itself uses the sharp law on the closed collar.
-/

set_option autoImplicit false
noncomputable section
namespace Paper.ConnectedCutoff
open Matrix MeasureTheory
open scoped ContDiff

variable {N : ℕ+} {β t b : ℝ} {c : SU2 → ℝ} {f : ℝ → ℝ}

/-- A sharp wall and a smooth action on each retained plaquette. -/
def actionCutoff (t b : ℝ) (f : ℝ → ℝ) (g : SU2) : ℝ :=
  if size g ≤ t then Real.exp (-b * f (trace g.val).re) else 0

theorem tilt_cutoff (hc : IsCutoff c) (hf : ContDiff ℝ ∞ f) (b : ℝ) :
    IsCutoff (fun g => c g * Real.exp (-b * f (trace g.val).re)) := by
  obtain ⟨k,hk,h⟩ := hc.smooth
  refine ⟨⟨fun z => k z * Real.exp (-b * f z),hk.mul (contDiff_const.mul hf).exp,
    fun g => by rw [h g]⟩,fun g => mul_nonneg (hc.nonneg g) (Real.exp_pos _).le,
    mul_pos hc.one (Real.exp_pos _),fun g hg => hc.small g ?_⟩
  exact left_ne_zero_of_mul hg

private theorem weight_mul_zero (c d : SU2 → ℝ) (U : GaugeField N) :
    wilsonWeight 0 (fun g => c g * d g) U = wilsonWeight 0 c U * wilsonWeight 0 d U := by
  unfold wilsonWeight
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  by_cases h : p.2.1 < p.2.2 <;> simp [h]

theorem restrict_action_reading (h : ∀ g, size g ≤ t → c g = 1)
    (O : GaugeField (N*2) → Grassmann N) :
    reading 0 (actionCutoff t b f) O = (collar N t).indicator
      (reading 0 (fun g => c g * Real.exp (-b * f (trace g.val).re)) O) := by
  have eq : actionCutoff t b f =
      fun g => (if size g ≤ t then (1 : ℝ) else 0) * Real.exp (-b * f (trace g.val).re) := by
    funext g
    by_cases hg : size g ≤ t <;> simp [actionCutoff,hg]
  funext U
  rw [eq]
  unfold reading
  rw [weight_mul_zero,restrict_weight (N := N) h U]
  by_cases hu : U ∈ collar N t
  · rw [Set.indicator_of_mem hu,Set.indicator_of_mem hu,weight_mul_zero]
  · rw [Set.indicator_of_notMem hu,Set.indicator_of_notMem hu,zero_mul,Complex.ofReal_zero,zero_mul]

/-- Both assertions hold for any real coupling and any smooth trace action. -/
theorem action_finite (hf : ContDiff ℝ ∞ f) (ht : 0 < t) (hs : t ≤ 1/2000)
    {O : GaugeField (N*2) → Grassmann N} (hO : Tame O) :
    Integrable (reading 0 (actionCutoff t b f) O) (gaugeMeasure (N*2)) ∧
      latticeIntegral (N := N) 0 (actionCutoff t b f) (fun _ => 1) ≠ 0 := by
  obtain ⟨p,hp,_,flat⟩ := plateau_exists (δ := 2*t) (by linarith) (by linarith)
  have h : ∀ g, size g ≤ t → p g = 1 := fun g hg => flat g (by linarith)
  have hc := tilt_cutoff hp hf b
  constructor
  · rw [restrict_action_reading h]
    exact (finite hc hO).indicator (collar_closed N t).measurableSet
  · change (∫ U, reading (N := N) 0 (actionCutoff t b f) (fun _ => 1) U
      ∂gaugeMeasure (N*2)) ≠ 0
    rw [restrict_action_reading h,integral_indicator (collar_closed N t).measurableSet]
    exact vacuum_ne hc (collar_nhds N ht)

/-- Subtract the sharp expectation times the vacuum difference before integration. -/
def actionCentered (β : ℝ) (c : SU2 → ℝ) (t b : ℝ) (f : ℝ → ℝ)
    (O O' : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : ℂ :=
  (reading β c O U - reading 0 (actionCutoff t b f) O' U) -
    expectation 0 (actionCutoff t b f) O' *
      (reading (N := N) β c (fun _ => 1) U -
        reading (N := N) 0 (actionCutoff t b f) (fun _ => 1) U)

/-- Exactly the finite facts used at the smooth endpoint. Both the abstract
cutoff and the concrete positive-type factor have these properties. -/
def FiniteLaw (c : SU2 → ℝ) : Prop :=
  ∀ (N : ℕ+) (β : ℝ), latticeIntegral (N := N) β c (fun _ => 1) ≠ 0 ∧
    ∀ O : GaugeField (N*2) → Grassmann N, Tame O →
      Integrable (reading β c O) (gaugeMeasure (N*2))

theorem smooth_finite_law (hc : IsCutoff c) : FiniteLaw c := by
  intro N β
  have hv := vacuum_ne (N := N) (β := β) hc (s := Set.univ) Filter.univ_mem
  rw [setIntegral_univ] at hv
  exact ⟨hv,fun O h => finite hc h⟩

theorem gram_finite_law {δ : ℝ} (hd : 0 < δ) (hs : δ ≤ 1/1000) :
    FiniteLaw (haarGram (unitBump δ)) :=
  fun N β => (gram_lattice (N := N) β hd hs).2

theorem compare_action (hc : FiniteLaw c) (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (hs : t ≤ 1/2000)
    {O O' : GaugeField (N*2) → Grassmann N} (hO : Tame O) (hO' : Tame O') :
    expectation β c O - expectation 0 (actionCutoff t b f) O' =
    (∫ U, actionCentered β c t b f O O' U ∂gaugeMeasure (N*2)) /
      latticeIntegral (N := N) β c (fun _ => 1) := by
  obtain ⟨hv,hi⟩ := hc N β
  have hw := action_finite (N := N) (b := b) hf ht hs (tame_const 1)
  exact retuned (hi O hO) (action_finite (b := b) hf ht hs hO').1
    (hi _ (tame_const 1)) hw.1 hv hw.2

/-- Exact comparison for an arbitrary ordered word and a joint test on its sites. -/
theorem compare_action_words (hc : FiniteLaw c) (hf : ContDiff ℝ ∞ f)
    (ht : 0 < t) (hs : t ≤ 1/2000)
    {k : ℕ} (a : ℝ) (Z Z' : Matrix Field Field ℂ)
    (l : Fin k → Field) (φ : (Fin k → Space) → ℂ) :
    latticeCorrelation (N := N) a β c Z l φ -
    latticeCorrelation (N := N) a 0 (actionCutoff t b f) Z' l φ =
    ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * φ (fun j => position a (x j)) *
      ((∫ U, actionCentered β c t b f (column x l Z) (column x l Z') U ∂gaugeMeasure (N*2)) /
       latticeIntegral (N := N) β c (fun _ => 1)) := by
  unfold latticeCorrelation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_sub]
  exact congrArg (_ * ·) (compare_action (β := β) (b := b) hc hf ht hs
    (column_tame x l Z) (column_tame x l Z'))

end Paper.ConnectedCutoff
