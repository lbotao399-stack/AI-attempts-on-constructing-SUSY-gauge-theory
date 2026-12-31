import TargetReconstruction.Energy.Real.Regular
import TargetReconstruction.Energy.Real.Band
import TargetReconstruction.Energy.Slope.Reading

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Reading.lean` (#2558, Guo Shaoyang).

 The derivative of the physical ratio in the real parameter converges before any secant selection. The unit in the final slot of reading denotes the parameter derivative. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

open Recon.FamLim

theorem sensed_limit (g : RealData X) (s : PairLimit X c D P) (i : ℕ) {x : ℝ}
    (hx : x ∈ Ioo X.lo X.hi) (hD : (D i 0 x).re ≠ 0) (hP : (P i 0 x).re ≠ 0) :
    Tendsto (fun j => sensed X i (c j) x) atTop (𝓝 (reading X D P 1 i x)) := by
  have hx' := Ioo_subset_Icc_self hx
  have mb := real_inside g hx'
  obtain ⟨M,hM⟩ := g.size
  have re {f : ℕ → ℂ → ℂ} {k : ℂ → ℂ} (t : TendstoLocallyUniformlyOn f k atTop (Metric.ball 0 X.R)) :
      Tendsto (fun j => (f j x).re) atTop (𝓝 (k x).re) :=
    (Complex.continuous_re.tendsto _).comp (t.tendsto_at mb)
  have tF := re (real_F s i)
  have tP := re (real_P s i)
  have tF' := re ((real_F s i).deriv (.of_forall fun j => (hM i _).1) Metric.isOpen_ball)
  have tP' := re ((real_P s i).deriv (.of_forall fun j => (hM i _).2.1) Metric.isOpen_ball)
  have lim := (((((tP'.mul tF).sub (tP.mul tF')).div (tF.pow 2) (pow_ne_zero 2 hD)).div
    (tP.div tF hD) (div_ne_zero hP hD)).const_mul (-(3 / (4 * Real.pi ^ 2)))).div_const (X.V i)
  have dq := ((deriv_re (s.holo i 0).2 mb).fun_div (deriv_re (s.holo i 0).1 mb) hD).deriv
  simp only [reading, Pi.one_apply, Complex.one_re, div_one, logDeriv_apply]
  rw [dq]
  refine lim.congr fun j => ?_
  rw [sensed, logDeriv_apply, (rat_deriv g i (c j) hx).deriv, g.ratio i _ x hx']
  rfl

end RealSlopes
