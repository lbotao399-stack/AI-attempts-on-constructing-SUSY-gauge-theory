import RimWeight

/-!
# A finite probability measure on nested edge intervals
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ENNReal
namespace GoT.SlowEdge
variable {T : Theory}

def part (e h : ℝ) (n : ℕ) : Measure ℝ :=
  (weight n / ENNReal.ofReal h) • volume.restrict (Ioc e (e+h))

def mix (e : ℝ) (b : ℕ → ℝ) : Measure ℝ := Measure.sum fun n => part e (b n) n

theorem part_apply {s : Set ℝ} (hs : MeasurableSet s) (e h : ℝ) (n : ℕ) :
    part e h n s = weight n / ENNReal.ofReal h * volume (s ∩ Ioc e (e+h)) := by
  rw [part,Measure.smul_apply,Measure.restrict_apply hs,smul_eq_mul]

theorem part_total (e : ℝ) {h : ℝ} (a : 0 < h) (n : ℕ) : part e h n univ = weight n := by
  rw [part_apply MeasurableSet.univ,univ_inter,Real.volume_Ioc,add_sub_cancel_left]
  exact ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr a).ne' ENNReal.ofReal_ne_top

theorem mix_total (e : ℝ) {b : ℕ → ℝ} (hb : ∀ n, 0 < b n) :
    mix e b univ = 1 := by
  rw [mix,Measure.sum_apply _ MeasurableSet.univ]
  simp_rw [fun n => part_total e (hb n) n]
  exact weight_total

#print axioms GoT.SlowEdge.part
#print axioms GoT.SlowEdge.mix
#print axioms GoT.SlowEdge.part_apply
#print axioms GoT.SlowEdge.part_total
#print axioms GoT.SlowEdge.mix_total
end GoT.SlowEdge
