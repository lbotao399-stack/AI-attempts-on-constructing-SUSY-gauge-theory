import TargetReconstruction.Energy.Real.Blends
import TargetReconstruction.Energy.Slope.Chain

/-! Port to Lean 4.32 of `n1/research/overlap_real_slopes_20261231/RealSlopes/Chain.lean` (#2558, Guo Shaoyang).

 Real differentiation of the regularized ratio on the open interval. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.FamLim

theorem real_blend_derivative (g : RealData X) (i N : ℕ) {x a : ℝ}
    (hx : x ∈ Icc X.lo X.hi) (ha : 0 < a) :
    HasDerivAt (fun w : ℝ => Real.log ‖blend X i N a w‖ / X.V i)
      ((logDeriv (blend X i N a) x).re / X.V i) x := by
  obtain ⟨_,b⟩ := g.size
  have h := Metric.isOpen_ball.mem_nhds (real_inside g hx)
  have u : DifferentiableAt ℂ (blend X i N a) x :=
    ((b i N).2.1.differentiableAt h).add (((b i N).1.differentiableAt h).const_mul _)
  have t := u.hasDerivAt.clog (Complex.mem_slitPlane_iff.mpr (.inl (real_blend_pos g i N ha hx)))
  simpa only [Complex.log_re, logDeriv_apply] using t.real_of_complex.div_const (X.V i)

theorem real_speed_eq (g : RealData X) (i N : ℕ) {x u : ℝ} (hx : x ∈ Ioo X.lo X.hi)
    (h : HasDerivAt (X.rat i N) u x) :
    speed X i N x = (u / (X.rat i N x + (offset X i N + 1)) -
        u / (X.rat i N x + offset X i N)) / X.V i := by
  have p := offset_pos X i N
  have t := Ioo_subset_Icc_self hx
  have a := real_ratio_nn g i N t
  have m : HasDerivAt (depth X i N) (speed X i N x) x :=
    (real_blend_derivative g i N t (add_pos p one_pos)).sub (real_blend_derivative g i N t p)
  have f := (h.add_const (offset X i N + 1)).log (by dsimp; positivity)
  have k := (h.add_const (offset X i N)).log (by dsimp; positivity)
  apply m.unique
  apply ((f.sub k).div_const (X.V i)).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using real_depth_formula g i N hy

end RealSlopes
