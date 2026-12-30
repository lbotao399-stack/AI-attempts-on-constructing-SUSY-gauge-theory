import StressSamples.Sharp
import StressSamples.Envelope

/-! A countable list of preassigned diagonal paths can miss the same positive shift in an ordered limit. -/
noncomputable section
open MeasureTheory Filter Topology Set GoT LatticeGap
open scoped ContDiff ComplexConjugate InnerProductSpace
open StressReadings
namespace StressSamples

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

open Finset

def cap (N : ℕ → ℕ → ℕ) (i : ℕ) :=
  (range (i+1)).sup fun j => (range (i+1)).sup (N j)

theorem cap_bound {i m j : ℕ} (N : ℕ → ℕ → ℕ) (hj : j ≤ i) (hm : m ≤ i) :
    N j m ≤ cap N i := by
  have ha : j ∈ range (i+1) := mem_range.mpr (by omega)
  have hb : m ∈ range (i+1) := mem_range.mpr (by omega)
  exact (le_sup (f := N j) hb).trans
    (le_sup (f := fun l => (range (i+1)).sup (N l)) ha)

def switch (N : ℕ → ℕ → ℕ) (i u : ℕ) : ℝ :=
  if u ≤ cap N i then 1 else 2

theorem switch_pos (N : ℕ → ℕ → ℕ) (i u : ℕ) : 0 < switch N i u := by
  unfold switch
  split <;> norm_num

theorem switch_late (N : ℕ → ℕ → ℕ) (i : ℕ) :
    ∀ᶠ u in atTop, switch N i u = 2 :=
  (eventually_gt_atTop _).mono fun _ h => if_neg (not_le.mpr h)

theorem switch_path (N : ℕ → ℕ → ℕ) {i : ℕ → ℕ} (hi : StrictMono i) (j : ℕ) :
    ∀ᶠ m in atTop, switch N (i m) (N j m) = 1 := by
  filter_upwards [eventually_ge_atTop j] with m hm
  exact if_pos (cap_bound N (hm.trans (hi.id_le m)) (hi.id_le m))

/-- At each period every sufficiently late cutoff sees precisely the second constant.
Every prescribed path instead sees the entire first array eventually, at every length. -/
theorem defeats_list (i N : ℕ → ℕ → ℕ) (hi : ∀ j, StrictMono (i j)) :
    ∃ a : ℕ → ℕ → ℝ, (∀ j n, 0 < a j n) ∧
      (∀ j, ∀ᶠ n in atTop, ∀ k, constantData k (a j n) = constantData k 2) ∧
      (∀ t, ∀ᶠ m in atTop, ∀ k, constantData k (a (i t m) (N t m)) = constantData k 1) ∧
      (∀ k, constantData (k+1) 1 ≠ constantData (k+1) 2) := by
  refine ⟨switch N,switch_pos N,?_,?_,?_⟩
  · intro j
    filter_upwards [switch_late N j] with n hn
    simp [hn]
  · intro t
    filter_upwards [switch_path N (hi t) t] with m hm
    simp [hm]
  · intro k h
    have v : (centers (k+1)).Nonempty := by
      by_contra hv
      have ha := (centers_spec (k+1)).2.2 (anchor_mem (k+1))
      rw [Set.not_nonempty_iff_eq_empty.mp hv, closure_empty] at ha
      exact ha
    obtain ⟨x,hx⟩ := v
    have eq := congrFun (congrFun h ⟨x,hx⟩) 0
    rw [constantData_apply, constantData_apply] at eq
    have e := mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr (mass_pos x 0).ne') eq
    norm_num at e

#print axioms StressSamples.cap
#print axioms StressSamples.cap_bound
#print axioms StressSamples.switch
#print axioms StressSamples.switch_pos
#print axioms StressSamples.switch_late
#print axioms StressSamples.switch_path
#print axioms StressSamples.defeats_list

end StressSamples
