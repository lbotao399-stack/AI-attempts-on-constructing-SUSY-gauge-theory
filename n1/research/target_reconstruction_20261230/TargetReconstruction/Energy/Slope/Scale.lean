import TargetReconstruction.Energy.Slope.Chain

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Scale.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 Exact conversion from the slope to the lattice energy wherever
the finite magnetic ratio is positive. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}


open Recon.FamLim Recon.Family

theorem convert_formula {u y t w v : ℝ} (p : 0 < y) (h : 0 < t) (r : 0 < w) :
    (u / (y + (t + 1)) - u / (y + t)) / v =
      (4 * Real.pi ^ 2 / 3) * w * y / ((y + (t + 1)) * (y + t)) *
        (-(3 / (4 * Real.pi ^ 2)) * (u * w⁻¹ / y) / v) := by
  rw [← mul_div_assoc]
  congr 1
  have a := Real.pi_pos
  have f : 0 < y + (t + 1) := by positivity
  have k : 0 < y + t := by positivity
  field_simp
  ring

theorem conversion (g : Facts X) (i N : ℕ) {x : ℝ} (hx : x ∈ Ioo X.lo X.hi)
    (p : 0 < X.rat i N x) :
    speed X i N x = (4 * Real.pi ^ 2 / 3) * (deriv (X.b i N) x).re * X.rat i N x /
      ((X.rat i N x + (offset X i N + 1)) * (X.rat i N x + offset X i N)) * X.en i N x := by
  have hx' := Ioo_subset_Icc_self hx
  have mb := inside g hx'
  obtain ⟨_, hM⟩ := g.size
  obtain ⟨_, hC⟩ := g.coupling
  obtain ⟨_, a0, _, _, ha⟩ := rates g
  have hr := a0.trans_le (ha i N x hx').1
  have hb : HasStrictDerivAt (fun y : ℝ => (X.b i N y).re) (deriv (X.b i N) x).re x :=
    ((((hC i N).1.analyticAt (Metric.isOpen_ball.mem_nhds mb)).contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero).real_of_complex
  have hd := (deriv_re (hM i N).2.1 mb).div (deriv_re (hM i N).1 mb) (g.real i N x hx').2.1.ne'
  have u := hd.congr_of_eventuallyEq (f₁ := X.rat i N)
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using g.ratio i N y hy)
  have q := logDeriv_of_comp (q := X.q i N) hb hr.ne' u (.of_forall fun _ => rfl)
  rw [speed_eq g i N hx u, Model.en, q]
  exact convert_formula p (offset_pos X i N) hr

end SlopeSelection
