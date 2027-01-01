import TargetReconstruction.Energy.Real.Band

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Diagonal.lean` (#2558, Guo Shaoyang).

 Take the new cutoff subsequence only after choosing the real coupling. Convergence is simultaneous over all periods. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

theorem converge_band {a b : ℝ} (ha : 0 < a) (band : RealBand X a b)
    {x : ℝ} (hx : x ∈ Ioo X.lo X.hi) {c : ℕ → ℕ} {p : ℕ → ℝ}
    (t : ∀ i, Tendsto (fun n => sensed X i (c n) x) atTop (𝓝 (p i))) :
    ∃ (z : ℕ → ℕ) (v : ℕ → ℝ), StrictMono z ∧
      ∀ i, v i ∈ Icc a b ∧ Tendsto (fun n => X.en i (c (z n)) x) atTop (𝓝 (p i / v i)) := by
  choose f k eq using fun (n i : ℕ) => band i (c n) x hx
  have box : IsCompact {g : ℕ → ℝ | ∀ i, g i ∈ Icc a b} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨v,hv,z,hz,h⟩ := box.tendsto_subseq (x := f) k
  refine ⟨z,v,hz,fun i => ⟨hv i,?_⟩⟩
  have w := tendsto_pi_nhds.mp h i
  have tv := ((t i).comp hz.tendsto_atTop).div w (ha.trans_le (hv i).1).ne'
  refine tv.congr fun n => ?_
  have pos := ha.trans_le (k (z n) i).1
  change sensed X i (c (z n)) x / f (z n) i = _
  rw [eq, mul_div_cancel_left₀ _ pos.ne']

end RealSlopes
