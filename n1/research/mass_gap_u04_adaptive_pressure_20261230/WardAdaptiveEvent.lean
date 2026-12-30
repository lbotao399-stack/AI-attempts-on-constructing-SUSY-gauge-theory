import XuGap.WardAdaptivePoint

/-!
# Mass of an ordinary fixed Borel event and its local cell comparison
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

def event (v : ℝ) (s : Set (Config n)) := ∫ U in s, seaEntry β m v U ∂linkMeasure n

theorem event_nn (e : Even n) (v : ℝ) (s : Set (Config n)) : 0 ≤ event β m v s :=
  integral_nonneg fun U => seaEntry_nn β m e U

def part (b : ℝ) (i : Key J (slotCount n)) :=
  ∫ U in cell (n := n) β m b i, envelope β m 2 16 b U ∂linkMeasure n

def direct (b : ℝ) (i : Key J (slotCount n)) :=
  multiplier i.1.val i.2.val * event β m (vAt b i) (cell (n := n) β m b i)

theorem part_bounds (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (i : Key J (slotCount n)) :
    part (n := n) β m b i ≤ 2*Real.exp 4 * direct (n := n) β m b i ∧
    direct (n := n) β m b i ≤ 13*Real.exp 2 * part (n := n) β m b i := by
  have h : direct (n := n) β m b i =
      ∫ U in cell (n := n) β m b i, atCell β m b i U ∂linkMeasure n := by
    rw [direct,event,← integral_const_mul]
    rfl
  rw [h,part,← integral_const_mul,← integral_const_mul]
  have hp := envelope_integrable (n:=n) β m 2 16 b (by decide)
  have ht := atCell_int β m e b i
  constructor
  · apply integral_mono_ae hp.integrableOn (ht.integrableOn.const_mul _)
    filter_upwards [ae_restrict_mem (cell_measurable β m e hb i)] with U hi
    exact (point β m e hm hu hb hs i U hi).1
  · apply integral_mono_ae ht.integrableOn (hp.integrableOn.const_mul _)
    filter_upwards [ae_restrict_mem (cell_measurable β m e hb i)] with U hi
    exact (point β m e hm hu hb hs i U hi).2

#print axioms XuGap.WardAdaptive.event
#print axioms XuGap.WardAdaptive.event_nn
#print axioms XuGap.WardAdaptive.part
#print axioms XuGap.WardAdaptive.direct
#print axioms XuGap.WardAdaptive.part_bounds

end XuGap.WardAdaptive
