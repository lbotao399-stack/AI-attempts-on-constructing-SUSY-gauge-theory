import XuGap.WardAdaptiveLocal
import XuGap.WardAdaptiveCells
import XuGap.WardDefectEnvelope

/-!
# Pointwise inequalities with the original gauge weight and no division by a Pfaffian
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

def vAt {N : ℕ} (b : ℝ) (i : Key J N) := radius b i.1.val ^ 2

def atCell (b : ℝ) (i : Key J (slotCount n)) (U : Config n) :=
  multiplier i.1.val i.2.val * seaEntry β m (vAt b i) U

theorem atCell_int (e : Even n) (b : ℝ) (i : Key J (slotCount n)) :
    Integrable (atCell (n := n) β m b i) (linkMeasure n) :=
  (seaEntry_int β m e).const_mul _

theorem point (e : Even n) (hm : 0 ≤ m) (hu : m ≤ 1) (hb : 0 < b) (hs : 2*b^2 < 1)
    (i : Key J (slotCount n)) (U : Config n) (hi : U ∈ cell β m b i) :
    envelope β m 2 16 b U ≤ (2*Real.exp 4) * atCell β m b i U ∧
    atCell β m b i U ≤ (13*Real.exp 2) * envelope β m 2 16 b U := by
  rw [atCell,seaEntry_eq β m e, envelope]
  by_cases hp : gaugeDensity β U = 0
  · simp [hp]
  have hd : 0 < gaugeDensity β U := lt_of_le_of_ne (density_nonneg _ _) (Ne.symm hp)
  have hj := gate_first β m hb U hp hi.1
  have hv := slot_range hb hs i.1.val
  have hk := bucket_first β m e hm hu hv.1 hv.2 hi.2
  rw [seaEntry_eq β m e,seaEntry_eq β m e,
    mul_left_comm (2^i.2.val),mul_left_comm 2 (gaugeDensity β U)] at hk
  have h := local_comparison (kernel U m) hb hv.2 (WardResolvent.physical_cap β U m hp hm hu)
    hj.1 hj.2 (le_of_mul_le_mul_left hk.1 hd) (le_of_mul_le_mul_left hk.2 hd)
  rw [mul_left_comm (multiplier _ _),mul_left_comm (2*Real.exp 4),mul_left_comm (13*Real.exp 2)]
  exact ⟨mul_le_mul_of_nonneg_left h.1 hd.le,mul_le_mul_of_nonneg_left h.2 hd.le⟩

#print axioms XuGap.WardAdaptive.vAt
#print axioms XuGap.WardAdaptive.atCell
#print axioms XuGap.WardAdaptive.atCell_int
#print axioms XuGap.WardAdaptive.point

end XuGap.WardAdaptive
