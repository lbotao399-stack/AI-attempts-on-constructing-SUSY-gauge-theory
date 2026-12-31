import ChargedWave.Mixing
import Mathlib.Analysis.SpecialFunctions.Log.Summable

/-! The signed odd/even ratio on a remaining interval of the charged block. Both endpoints and all step entries may change with the physical history. -/

noncomputable section

open Filter Topology Set Function
open Complex ChargedWave
namespace ChiralAlignment

def tail (s : ℕ → Step) (q N : ℕ) :=
  ∏ j ∈ Finset.Ico q N, (s j).odd / (s j).even

variable {b : ℕ → ℝ} {s : ℕ → Step} {q N : ℕ}

def Allow (s : ℕ → Step) (b : ℕ → ℝ) (q N : ℕ) : Prop :=
  ∀ j ∈ Finset.Ico q N, (s j).even ≠ 0 ∧ 2 * |(s j).mix| ≤ b j * |(s j).even|

theorem ratio_bound (u : Step) {w : ℝ} (p : u.even ≠ 0)
    (h : 2 * |u.mix| ≤ w * |u.even|) : ‖u.odd / u.even - 1‖ ≤ w := by
  rw [Real.norm_eq_abs,div_sub_one p,abs_div,div_le_iff₀ (abs_pos.mpr p)]
  rwa [show u.odd - u.even = -(2 * u.mix) by unfold Step.odd Step.even; ring,
    abs_neg,abs_mul,abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem cost (h : Allow s b q N) :
    ‖tail s q N - 1‖ ≤ Real.exp (∑ j ∈ Finset.Ico q N, b j) - 1 := by
  have k := (Finset.Ico q N).norm_prod_one_add_sub_one_le
    (fun j => (s j).odd / (s j).even - 1)
  simp only [show ∀ v : ℝ, 1+(v-1)=v from fun v => by ring] at k
  have u := Finset.sum_le_sum (s := Finset.Ico q N)
    (f := fun j => ‖(s j).odd / (s j).even - 1‖) (g := b)
    (fun j t => ratio_bound _ (h j t).1 (h j t).2)
  exact k.trans (sub_le_sub (Real.exp_le_exp.mpr u) le_rfl)

theorem uniform (b0 : Summable b) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ q in atTop, ∀ N s, Allow s b q N → ‖tail s q N - 1‖ < ε := by
  have k : {x : ℝ | Real.exp x - 1 < ε} ∈ 𝓝 (0:ℝ) := by
    have c : ContinuousAt (fun a : ℝ => Real.exp a - 1) 0 := by fun_prop
    exact c.preimage_mem_nhds (Iio_mem_nhds (by simpa using p))
  obtain ⟨t,ht⟩ := b0.vanishing k
  filter_upwards [eventually_gt_atTop (t.sup id)] with q h
  intro N s w
  apply (cost w).trans_lt
  apply ht
  exact Finset.disjoint_left.mpr fun j hj tj =>
    (not_lt_of_ge (Finset.mem_Ico.mp hj).1) (lt_of_le_of_lt (Finset.le_sup (f := id) tj) h)

theorem capped (h : ∀ j ∈ Finset.Ico q N, |(s j).diag - 1| ≤ 1/4 ∧
    |(s j).mix| ≤ 1/4 ∧ |(s j).mix| ≤ b j) : Allow s (fun j => 4 * b j) q N := by
  intro j hj
  obtain ⟨d,m,r⟩ := h j hj
  have v : 1/2 ≤ (s j).even := by
    unfold Step.even
    linarith [(abs_le.mp d).1,(abs_le.mp m).1]
  have z := (abs_nonneg (s j).mix).trans r
  refine ⟨by linarith,?_⟩
  change 2 * |(s j).mix| ≤ 4 * b j * |(s j).even|
  calc
    _ ≤ 2 * b j := mul_le_mul_of_nonneg_left r (by norm_num)
    _ = 4 * b j * (1 / 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (v.trans (le_abs_self _)) (by positivity)

end ChiralAlignment

#print axioms ChiralAlignment.ratio_bound
#print axioms ChiralAlignment.cost
#print axioms ChiralAlignment.uniform
#print axioms ChiralAlignment.capped
