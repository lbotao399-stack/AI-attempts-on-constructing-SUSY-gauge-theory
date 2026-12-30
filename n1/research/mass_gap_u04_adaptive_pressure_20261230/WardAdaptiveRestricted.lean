import XuGap.WardAdaptiveDirect

/-!
# Ordinary partition masses suffice, including null cells
-/

noncomputable section
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1SourceWellDefinedU01

open scoped Matrix BigOperators
open XuGap.WardGram XuGap.WardDefect
namespace XuGap.WardAdaptive

variable {n : ℕ} [NeZero n] (β m : ℝ)

variable {b : ℝ} {J : ℕ}

def squarePart (b : ℝ) (i : Key J (slotCount n)) :=
  4^i.1.val * ((event β m (vAt b i) (cell (n:=n) β m b i))^2 /
      event β m (2*vAt b i) (cell (n:=n) β m b i))

theorem event_bucket (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1) (hb : 0 < b)
    (hs : 2*b^2 < 1) (i : Key J (slotCount n)) :
    let s := cell (n:=n) β m b i
    let x := event β m (vAt b i) s
    let y := event β m (2*vAt b i) s
    y ≤ 2^i.2.val * x ∧ 2^i.2.val * x ≤ 2*y := by
  have hv := slot_range hb hs i.1.val
  have hx := (seaEntry_int (v:=vAt b i) β m e).integrableOn (s := cell β m b i)
  have hy := (seaEntry_int (v:=2*vAt b i) β m e).integrableOn (s := cell β m b i)
  dsimp only [event]
  rw [← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae hy (hx.const_mul _)
    filter_upwards [ae_restrict_mem (cell_measurable β m e hb i)] with U hi
    exact (bucket_first β m e hm hu hv.1 hv.2 hi.2).1
  · apply integral_mono_ae (hx.const_mul _) (hy.const_mul _)
    filter_upwards [ae_restrict_mem (cell_measurable β m e hb i)] with U hi
    exact (bucket_first β m e hm hu hv.1 hv.2 hi.2).2

theorem compare_cell {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {k : ℕ}
    (h₁ : y ≤ 2^k * x) (h₂ : 2^k * x ≤ 2*y) :
    x/2^k ≤ x^2/y ∧ x^2/y ≤ 2*(x/2^k) := by
  rcases hy.eq_or_lt with h | h
  · have he : x = 0 := by
      apply le_antisymm _ hx
      apply le_of_mul_le_mul_left _ (show 0 < (2:ℝ)^k by positivity)
      linarith
    simp [he]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) h,div_le_div_iff₀ h (by positivity)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hx]
  · linarith only [mul_le_mul_of_nonneg_left h₂ hx]

theorem squarePart_bounds (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1) (hb : 0 < b)
    (hs : 2*b^2 < 1) (i : Key J (slotCount n)) :
    direct (n:=n) β m b i ≤ squarePart (n:=n) β m b i ∧
      squarePart (n:=n) β m b i ≤ 2 * direct (n:=n) β m b i := by
  have h := event_bucket β m e hm hu hb hs i
  have he := compare_cell (event_nn β m e _ _) (event_nn β m e _ _) h.1 h.2
  rw [squarePart,direct,multiplier, div_mul_eq_mul_div, mul_div_assoc, mul_left_comm 2]
  exact ⟨mul_le_mul_of_nonneg_left he.1 (by positivity),mul_le_mul_of_nonneg_left he.2 (by positivity)⟩

#print axioms XuGap.WardAdaptive.squarePart
#print axioms XuGap.WardAdaptive.event_bucket
#print axioms XuGap.WardAdaptive.compare_cell
#print axioms XuGap.WardAdaptive.squarePart_bounds

end XuGap.WardAdaptive
