import ChargeLimit.SlideLimit

/-! An energy-dependent truncation preserves the exact four-color cancellation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Insertion
variable {v : Space N → ℝ} {u : Mark N} {C a x l b y : ℝ}

open Model (twist quarter)

def Balanced (v : Space N → ℝ) := ∀ F, v (twist 1 F) + v (twist (quarter 0) F) +
  v (twist (quarter 1) F) + v (twist (quarter 2) F) = 0

def ramp (d a : ℝ) := min 1 (max 0 ((a-d)/d))

lemma ramp_range (d a : ℝ) : 0 ≤ ramp d a ∧ ramp d a ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩

lemma ramp_pos {d : ℝ} (hd : 0 < d) (h : 0 < ramp d a) : d ≤ a := by
  by_contra! ha
  have he : (a-d)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha.le) hd.le
  rw [ramp,max_eq_left he,min_eq_right zero_le_one] at h
  exact lt_irrefl _ h

lemma ramp_lt {d : ℝ} (hd : 0 < d) (h : ramp d a < 1) : a ≤ 2*d := by
  by_contra! ha
  have he : 1 ≤ (a-d)/d := (le_div_iff₀ hd).mpr (by linarith)
  rw [ramp,min_eq_left (he.trans (le_max_right ..))] at h
  exact lt_irrefl _ h

def removed (d : ℝ) (v : Space N → ℝ) (F : Space N) := ramp d (action 1 F) * v F

lemma removed_cont (d : ℝ) (hv : Continuous v) : Continuous (removed d v) :=
  (continuous_const.min (continuous_const.max
    (((Laplace.action_cont _).sub continuous_const).div_const d))).mul hv

theorem cancel (hv : Continuous v) (hz : Balanced v) (d β : ℝ) (c : SU2 → ℝ) :
    mean β c (removed d v) = 0 := by
  apply Model.cancelled _ _ (removed_cont d hv)
  intro F
  simp only [removed,Laplace.action,Model.base_twist,Model.action_rotate,← mul_add]
  rw [hz F,mul_zero]

end Insertion

end ChargeLimit.Thermal
