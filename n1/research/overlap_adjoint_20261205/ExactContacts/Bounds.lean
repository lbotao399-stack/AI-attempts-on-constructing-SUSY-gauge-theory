import ExactContacts.ChiralDensity

/-!
# Two finite source strengths bracket the original two-mark coefficient
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

structure Bracket (f : ℝ → ℝ) (x : ℝ) : Prop where
  lower : ∀ z : ℝ, 0 ≤ z → 32 * f (z/2) - f z ≤ z^4*x
  upper : ∀ z : ℝ, 0 ≤ z → z^4*x ≤ f z
  error : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → f z ≤ z^4*x + z^5*f 1

namespace Bracket

variable {f : ℝ → ℝ} {x c : ℝ}

theorem smul (h : Bracket f x) (v : 0 ≤ c) :
    Bracket (fun z => c * f z) (c*x) := by
  constructor
  · intro z p
    linarith only [mul_le_mul_of_nonneg_left (h.lower z p) v]
  · intro z p
    linarith only [mul_le_mul_of_nonneg_left (h.upper z p) v]
  intro z p b
  linarith only [mul_le_mul_of_nonneg_left (h.error z p b) v]

theorem sum {I : Type} [Fintype I] {F : ℝ → I → ℝ} {w : I → ℝ}
    (h : ∀ i, Bracket (fun z => F z i) (w i)) :
    Bracket (fun z => ∑ i, F z i) (∑ i, w i) := by
  constructor
  · intro z p
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => (h i).lower z p
  · intro z p
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (h i).upper z p
  intro z p q
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => (h i).error z p q

theorem integrate {I : Type} [MeasurableSpace I] {μ : Measure I}
    {F : ℝ → I → ℝ} {w : I → ℝ} (h : ∀ i, Bracket (fun z => F z i) (w i))
    (a : ∀ z, Integrable (F z) μ) (t : Integrable w μ) :
    Bracket (fun z => ∫ i, F z i ∂μ) (∫ i, w i ∂μ) := by
  constructor
  · intro z p
    rw [← integral_const_mul,← integral_sub ((a _).const_mul _) (a _),← integral_const_mul]
    exact integral_mono (((a _).const_mul _).sub (a _)) (t.const_mul _) fun i => (h i).lower z p
  · intro z p
    rw [←integral_const_mul]
    exact integral_mono (t.const_mul _) (a _) fun i => (h i).upper z p
  intro z p q
  rw [←integral_const_mul,←integral_const_mul,←integral_add (t.const_mul _) ((a _).const_mul _)]
  exact integral_mono (a _) ((t.const_mul _).add ((a _).const_mul _)) fun i => (h i).error z p q

end Bracket

theorem coefficient_bracket (b : Geometry) (β : ℝ) (p q : Point b.n) (U : Config b.n) :
    Bracket (fun z => differenceDensity β z p q U) (linkEntry β p q U) := by
  unfold differenceDensity linkEntry
  by_cases h : twistedGauge β U = 0
  · simp only [h,zero_mul]
    constructor <;> intros <;> simp
  apply Bracket.smul _ (gauge_positive _ _)
  have a : Magnetic.gaugeDensity β U ≠ 0 := (gauge_eq β U) ▸ h
  have e := magnetic_gw a
  have t := magnetic_reachable a
  rw [native_entry b h]
  exact ⟨fun _ u => (difference_bounds e t p q u).2.1,
    fun _ u => (difference_bounds e t p q u).2.2,fun _ u v => difference_error e t p q u v⟩

end ExactContacts.Marked
