import TargetReconstruction.Energy.Slope.Values
import TargetReconstruction.Energy.Slope.Scale

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Speed.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 After the cutoff limit the regularized slope is a bounded positive
multiple of the original energy. The multiplier has a common floor. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


def factor (D P d : ℕ → ℕ → ℂ → ℂ) (i : ℕ) (x : ℝ) :=
  4 * Real.pi ^ 2 / 3 * (d i 0 x).re / (share D P i x + 1)

def velocity (X : Model) (D P d : ℕ → ℕ → ℂ → ℂ) (i : ℕ) (x : ℝ) :=
  factor D P d i x * reading X D P d i x

theorem speed_limit (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c)
    (i : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi)
    (t : X.At x i c (deficit X D i x) (share D P i x) (reading X D P d i x)) :
    Tendsto (fun j => speed X i (c j) x) atTop (𝓝 (velocity X D P d i x)) := by
  have p := t.pos
  have b := real_limit ((raw_b s i).tendsto_at (inside g (Ioo_subset_Icc_self hx)))
  have u := (offset_limit g i).comp hc.tendsto_atTop
  have a := t.ratio
  have v := (((b.const_mul (4 * Real.pi ^ 2 / 3)).mul a).div
    ((a.add (u.add_const 1)).mul (a.add u)) (by positivity)).mul t.energy
  have k := v.congr' (show (fun j => _ ) =ᶠ[atTop] fun j => speed X i (c j) x from by
    filter_upwards [a.eventually (lt_mem_nhds p)] with j hj
    exact (conversion g i (c j) hx hj).symm)
  simpa only [add_zero, zero_add, mul_div_mul_right _ _ p.ne', velocity, factor] using k

theorem factor_bounds (g : Facts X) {a b : ℝ} (ap : 0 < a) (A : Band X a b)
    (s : Raw X c D P d) (i : ℕ) {x : ℝ} (hx : x ∈ Icc X.lo X.hi)
    (p : 0 < share D P i x) (q : share D P i x ≤ 1) :
    4 * Real.pi ^ 2 / 3 * a / 2 ≤ factor D P d i x ∧
      factor D P d i x ≤ 4 * Real.pi ^ 2 / 3 * b := by
  obtain ⟨h,k⟩ := band_limit g A s i hx
  have u : 0 < 4 * Real.pi ^ 2 / 3 := by positivity
  refine ⟨?_, ?_⟩
  · change _ ≤ _ / (share D P i x + 1)
    rw [le_div_iff₀ (by positivity)]
    exact (show _ ≤ 4 * Real.pi ^ 2 / 3 * a from by
      nlinarith [mul_le_mul_of_nonneg_left q (mul_pos u ap).le]).trans
      (mul_le_mul_of_nonneg_left h u.le)
  exact (div_le_self (mul_pos u (ap.trans_le h)).le (by linarith : 1 ≤ share D P i x + 1)).trans
    (mul_le_mul_of_nonneg_left k u.le)

end SlopeSelection
