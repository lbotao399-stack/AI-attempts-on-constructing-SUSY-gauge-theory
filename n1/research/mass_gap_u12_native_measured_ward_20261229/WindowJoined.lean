import XuGap.WindowCells
import XuGap.WindowIntegral
import XuGap.WindowGrowth

/-!
# Total variation of the comparison error before gauge integration

A different subdivision can be used on each configuration. Only the
resulting nonnegative variation and the scalar error budget require
measurability for this inequality.
-/

noncomputable section
open MeasureTheory Filter Topology
open scoped BigOperators
namespace XuGap.Measured.Window

variable {A B H J R : Type*} [DecidableEq B] [Fintype J] [DecidableEq J] [NormedField R]

structure Resolution (A B H J R : Type*) where
  patterns : Finset A
  output : Finset B
  grid : A → J → Finset H
  label : A → (J → H) → B
  weight : A → (J → H) → R
  actual : A → J → H → R
  refLine : A → J → H → R

def Resolution.variation (s : Resolution A B H J R) :=
  ∑ b ∈ s.output, ‖cells s.patterns s.grid s.label s.weight s.actual b -
    cells s.patterns s.grid s.label s.weight s.refLine b‖

structure Resolution.Bounds (s : Resolution A B H J R) (P L M e : ℝ) : Prop where
  count : (s.patterns.card : ℝ) ≤ P
  weight : ∀ a ∈ s.patterns, ∀ c ∈ Fintype.piFinset (s.grid a), ‖s.weight a c‖ ≤ L
  actual : ∀ a ∈ s.patterns, ∀ j, (∑ v ∈ s.grid a j, ‖s.actual a j v‖) ≤ M
  refLine : ∀ a ∈ s.patterns, ∀ j, (∑ v ∈ s.grid a j, ‖s.refLine a j v‖) ≤ M
  change : ∀ a ∈ s.patterns, ∀ j, (∑ v ∈ s.grid a j, ‖s.actual a j v - s.refLine a j v‖) ≤ e

theorem resolved_cost (s : Resolution A B H J R) {P L M e : ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (he : 0 ≤ e) (h : s.Bounds P L M e) :
    s.variation ≤ P * (L * rate (Fintype.card J) M) * e := by
  have hr : 0 ≤ rate (Fintype.card J) M := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hM _)
  have ht := cells_variation s.patterns s.output s.grid s.label s.weight s.actual s.refLine
    hL he h.weight h.actual h.refLine h.change
  exact ht.trans ((mul_le_mul_of_nonneg_right h.count
    (mul_nonneg hL (mul_nonneg hr he))).trans_eq (by ring))

theorem integrated_variation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Ω → Resolution A B H J R) {P L M : ℝ} {e : Ω → ℝ}
    (hL : 0 ≤ L) (hM : 0 ≤ M) (he : Integrable e μ)
    (hv : AEStronglyMeasurable (fun z => (s z).variation) μ)
    (h : ∀ᵐ z ∂μ, 0 ≤ e z ∧ (s z).Bounds P L M (e z)) :
    Integrable (fun z => (s z).variation) μ ∧
      (∫ z, (s z).variation ∂μ) ≤ P * (L * rate (Fintype.card J) M) * (∫ z, e z ∂μ) := by
  have hi := he.const_mul (P * (L * rate (Fintype.card J) M))
  have hb := h.mono fun z hz => resolved_cost (s z) hL hM hz.1 hz.2
  have hr := hi.mono' hv (by
    filter_upwards [hb] with z hz
    have h₀ : 0 ≤ (s z).variation := Finset.sum_nonneg fun _ _ => norm_nonneg _
    rwa [Real.norm_eq_abs, abs_of_nonneg h₀])
  exact ⟨hr, (integral_mono_ae hr hi hb).trans_eq (integral_const_mul _ _)⟩

theorem resolved_rapid {θ : ℝ} {p L M e v : ℕ → ℝ} (r : ℕ) (hθ : 0 < θ)
    (hp : Controlled θ p) (hl : Controlled θ L) (hm : Controlled θ M) (he : Rapid θ e)
    (h : ∀ᶠ n in atTop, 0 ≤ v n ∧ v n ≤ p n * (L n * rate r (M n)) * e n) :
    Rapid θ v := by
  have hr := (controlled_const hθ (r:ℝ)).mul (hm.pow hθ (r-1))
  refine ((hp.mul (hl.mul hr)).rapid_mul he).mono ?_
  filter_upwards [h] with n hn
  exact (abs_of_nonneg hn.1).trans_le (hn.2.trans (le_abs_self _))

#print axioms XuGap.Measured.Window.Resolution
#print axioms XuGap.Measured.Window.Resolution.variation
#print axioms XuGap.Measured.Window.Resolution.Bounds
#print axioms XuGap.Measured.Window.resolved_cost
#print axioms XuGap.Measured.Window.integrated_variation
#print axioms XuGap.Measured.Window.resolved_rapid

end XuGap.Measured.Window
