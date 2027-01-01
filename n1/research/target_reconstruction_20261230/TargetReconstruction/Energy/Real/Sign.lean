import TargetReconstruction.Energy.Real.Bounded
import TargetReconstruction.Energy.Slope.Sign

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Sign.lean` (#2558, Guo Shaoyang).

 The bounded-deficit sign applies along a point-dependent secondary subsequence. Its conclusion bounds a measurable function of the partition limits. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

theorem real_small_limits (g : RealData X) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ i in atTop, ∀ {c D P}, StrictMono c → PairLimit X c D P →
      (∫ x in Icc X.lo X.hi, clip (-velocity X D P 1 i x)) < ε := by
  obtain ⟨θ,t,C,hC,m⟩ := real_moment g
  obtain ⟨a,r,b,u,A⟩ := real_rates g
  let B := 4 * Real.pi ^ 2 / 3
  have bp : 0 < B := by unfold B; positivity
  let M := volume.real (Icc X.lo X.hi) + C.toReal
  have mp : 0 < M + 1 := by unfold M; positivity
  let δ := ε / (M + 1)
  have dp : 0 < δ := div_pos p mp
  have e : δ * M < ε := by
    rw [show ε = δ * (M + 1) from (div_mul_cancel₀ ε mp.ne').symm]
    exact mul_lt_mul_of_pos_left (lt_add_one _) dp
  filter_upwards [g.sign (-Real.log δ / θ) (δ/B/b) (div_pos (div_pos dp bp) u)] with i hi
  intro c D P hc s
  obtain ⟨b₀,b₁⟩ := real_expense g s hC m i
  apply lt_of_le_of_lt _ e
  refine priced dp (real_lower_clip g s hc i).1 b₀ b₁ ?_
  filter_upwards [ae_all_iff.2 (seen_ae g s hc)] with x hx
  have int := (hx i).1
  obtain ⟨z,v,hz,w⟩ := actual_limits r A int (c := c)
    (H := fun j => deficit X D j x) (r := fun j => share D P j x)
    (p := fun j => reading X D P 1 j x) fun j => (hx j).2
  obtain ⟨f,k⟩ := unit_bounds i (hx i).2.pos (hx i).2.upper
  refine stop_loss t dp bp (le_trans (by positivity) f) k ?_
  intro affordable
  have small := hi x int _ (hc.comp hz) _ _ _ (w i).2.1 affordable
  rw [← neg_div, div_le_iff₀ (r.trans_le (w i).1.1)] at small
  exact small.trans ((mul_le_mul_of_nonneg_left (w i).1.2
    (div_pos (div_pos dp bp) u).le).trans (div_mul_cancel₀ _ u.ne').le)

end RealSlopes
