import TargetReconstruction.Energy.Slope.Rate

/-! Port to Lean 4.32 of `n1/research/overlap_energy_selection_20261231/SlopeSelection/Reading.lean` (#2368, Guo Shaoyang, assisted by GPT-6.3 Astra).

 The limiting energy on the common cutoff sequence.
The chain rule is the one proved in Recon.Family.logDeriv_of_comp.
Adapted from Recon.Family.energyLimit. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}


open Recon.FamLim

def reading (X : Model) (D P d : ℕ → ℕ → ℂ → ℂ) (i : ℕ) (x : ℝ) : ℝ :=
  -(3 / (4 * Real.pi ^ 2)) *
    (logDeriv (fun y : ℝ => (P i 0 y).re / (D i 0 y).re) x / (d i 0 x).re) / X.V i

theorem energy_limit (g : Facts X) (s : Raw X c D P d) (i : ℕ) {x : ℝ}
    (hx : x ∈ Ioo X.lo X.hi) (hD : (D i 0 x).re ≠ 0) (hP : (P i 0 x).re ≠ 0) :
    Tendsto (fun j => X.en i (c j) x) atTop (𝓝 (reading X D P d i x)) := by
  unfold reading
  have hx' := Ioo_subset_Icc_self hx
  have mb := inside g hx'
  obtain ⟨M, hM⟩ := g.size
  obtain ⟨C, hC⟩ := g.coupling
  obtain ⟨a, a0, b, _, ha⟩ := rates g
  have re {f : ℕ → ℂ → ℂ} {k : ℂ → ℂ} (t : TendstoLocallyUniformlyOn f k atTop (Metric.ball 0 X.R)) :
      Tendsto (fun j => (f j x).re) atTop (𝓝 (k x).re) := (Complex.continuous_re.tendsto _).comp (t.tendsto_at mb)
  have tF := re (raw_F s i)
  have tP := re (raw_P s i)
  have tb := re (raw_b s i)
  have tF' := re ((raw_F s i).deriv (.of_forall fun j => (hM i _).1) Metric.isOpen_ball)
  have tP' := re ((raw_P s i).deriv (.of_forall fun j => (hM i _).2.1) Metric.isOpen_ball)
  have d0 : (d i 0 x).re ≠ 0 := (a0.trans_le (band_limit g ha s i hx').1).ne'
  have lim := ((((((tP'.mul tF).sub (tP.mul tF')).div (tF.pow 2) (pow_ne_zero 2 hD)).mul (tb.inv₀ d0)).div (tP.div tF hD)
    (div_ne_zero hP hD)).const_mul (-(3 / (4 * Real.pi ^ 2)))).div_const (X.V i)
  have e1 : logDeriv (fun y : ℝ => (P i 0 y).re / (D i 0 y).re) x / (d i 0 x).re =
      ((deriv (P i 0) x).re * (D i 0 x).re - (P i 0 x).re * (deriv (D i 0) x).re) / (D i 0 x).re ^ 2 * (d i 0 x).re⁻¹ /
        ((P i 0 x).re / (D i 0 x).re) := by
    rw [logDeriv_apply, show deriv (fun y : ℝ => (P i 0 y).re / (D i 0 y).re) x = _ from
      ((deriv_re (s.holo i 0).2.1 mb).div (deriv_re (s.holo i 0).1 mb) hD).deriv, div_eq_mul_inv, div_mul_eq_mul_div]
  rw [e1]
  refine lim.congr fun j => ?_
  let N := c j
  have hb : HasStrictDerivAt (fun y : ℝ => (X.b i N y).re) (deriv (X.b i N) x).re x :=
    ((((hC i N).1.analyticAt (Metric.isOpen_ball.mem_nhds mb)).contDiffAt (n := 1)).hasStrictDerivAt one_ne_zero).real_of_complex
  have q := logDeriv_of_comp (q := X.q i N) hb (a0.trans_le (ha i N x hx').1).ne'
    ((deriv_re (hM i N).2.1 mb).div (deriv_re (hM i N).1 mb) (g.real i N x hx').2.1.ne')
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using g.ratio i N y hy)
  unfold Model.en
  rw [show c j = N from rfl, q]
  rfl

end SlopeSelection
