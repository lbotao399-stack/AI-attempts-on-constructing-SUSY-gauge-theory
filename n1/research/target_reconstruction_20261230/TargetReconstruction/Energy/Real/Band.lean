import TargetReconstruction.Energy.Real.Secants
import TargetReconstruction.Energy.Real.Data
import TargetReconstruction.Energy.Slope.Rate

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Band.lean` (#2558, Guo Shaoyang).

 The energy multiplied by a real secant. The same positive compact interval works for every period and cutoff. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.FamLim

def sensed (X : Model) (i N : ℕ) (x : ℝ) : ℝ :=
  -(3 / (4 * Real.pi ^ 2)) * logDeriv (X.rat i N) x / X.V i

theorem rat_deriv (g : RealData X) (i N : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi) :
    HasDerivAt (X.rat i N)
    (((deriv (X.FP i N) x).re * (X.F i N x).re - (X.FP i N x).re * (deriv (X.F i N) x).re)
      / (X.F i N x).re ^ 2) x := by
  have t := Ioo_subset_Icc_self hx
  obtain ⟨_,hM⟩ := g.size
  have m := real_inside g t
  have d := (deriv_re (hM i N).2.1 m).div (deriv_re (hM i N).1 m) (g.real i N x t).2.1.ne'
  exact d.congr_of_eventuallyEq (by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using g.ratio i N y hy)

def RealBand (X : Model) (a b : ℝ) : Prop :=
  ∀ (i N : ℕ) (x : ℝ), x ∈ Ioo X.lo X.hi →
    ∃ v ∈ Icc a b, sensed X i N x = v * X.en i N x

theorem real_rates (g : RealData X) : ∃ a > 0, ∃ b > 0, RealBand X a b := by
  obtain ⟨a,ha,B,hB⟩ := g.rate
  refine ⟨a,ha,max 1 B, zero_lt_one.trans_le (le_max_left ..), ?_⟩
  intro i N x hx
  have bd (y : ℝ) (hy : y ∈ Ioc x X.hi) :
      a*(y-x) ≤ (X.b i N y).re - (X.b i N x).re ∧
      (X.b i N y).re - (X.b i N x).re ≤ max 1 B*(y-x) := by
    obtain ⟨l,u⟩ := hB i N x (Ioo_subset_Icc_self hx) y ⟨hx.1.le.trans hy.1.le,hy.2⟩ hy.1.le
    exact ⟨l, u.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (sub_nonneg.mpr hy.1.le))⟩
  have d := rat_deriv g i N hx
  obtain ⟨v,hv,h⟩ := secant (B := fun y => (X.b i N y).re)
    ha hx.2 bd (g.smooth i N x hx) d
  refine ⟨v,hv,?_⟩
  rw [sensed, Model.en, logDeriv_apply, logDeriv_apply, d.deriv, h]
  unfold Model.rat
  ring

end RealSlopes
