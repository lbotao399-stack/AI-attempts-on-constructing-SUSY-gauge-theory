import TargetReconstruction.Energy.Slope.Reading

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Values.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Identify the three readings, including the original vacuum denominator. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


def share (D P : ℕ → ℕ → ℂ → ℂ) (i : ℕ) (x : ℝ) := (P i 0 x).re / (D i 0 x).re

theorem at_limit (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c)
    (i : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi) (hD : D i 0 x ≠ 0) (hP : P i 0 x ≠ 0) :
    X.At x i c (deficit X D i x) (share D P i x) (reading X D P d i x) ∧
    share D P i x ≤ 1 := by
  have hx' := Ioo_subset_Icc_self hx
  obtain ⟨p,q,u,n⟩ := limits_real g s hc i hx' hD hP
  have t := real_limit ((raw_F s i).tendsto_at (inside g hx'))
  have a := real_limit ((raw_P s i).tendsto_at (inside g hx'))
  refine ⟨⟨div_pos q p,?_,?_,energy_limit g s i hx p.ne' q.ne'⟩, (div_le_one p).2 u⟩
  · have b := (vpos g i).ne'
    rw [deficit, mul_neg, neg_neg, mul_div_cancel₀ _ b, Real.exp_log (norm_pos_iff.mpr hD), n]
    exact t
  · exact (a.div t p.ne').congr fun j => (g.ratio i (c j) x hx').symm

theorem almost_at (g : Facts X) (s : Raw X c D P d) (hc : StrictMono c) (i : ℕ) :
    ∀ᵐ x ∂volume.restrict (Icc X.lo X.hi), x ∈ Ioo X.lo X.hi ∧
      X.At x i c (deficit X D i x) (share D P i x) (reading X D P d i x) ∧
        share D P i x ≤ 1 := by
  filter_upwards [good_set g s i] with x hx
  exact ⟨hx.1, at_limit g s hc i hx.1 hx.2.1 hx.2.2⟩

end SlopeSelection
