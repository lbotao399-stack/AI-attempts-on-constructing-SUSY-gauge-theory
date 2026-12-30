import Recon.Proof.FamilyTools

/-! # The node `EnergyLimit`: the energy at a coupling where the limits are not zero

On the interval `q ∘ b = FP / F`, and `b` has a local inverse because its slope is bounded below. So `q` is differentiable at `b x`, and its
logarithmic derivative is that of `FP / F` divided by the slope. All terms converge. -/

noncomputable section
open Filter Set Topology
open LatticeDag.Energy

namespace Recon.Family
open Recon.FamLim

/-- The chain rule for a function `q` that is known only through `q ∘ b`. -/
theorem logDeriv_of_comp {q b u : ℝ → ℝ} {b' u' x : ℝ} (hb : HasStrictDerivAt b b' x) (h0 : b' ≠ 0) (hu : HasDerivAt u u' x)
    (e : ∀ᶠ y in 𝓝 x, q (b y) = u y) : logDeriv q (b x) = u' * b'⁻¹ / u x := by
  have hs := hb.hasStrictFDerivAt_equiv h0
  have gx : hb.localInverse b b' x h0 (b x) = x := hs.localInverse_apply_image
  have hg := (hb.to_localInverse h0).hasDerivAt
  have hc : HasDerivAt (fun t => u (hb.localInverse b b' x h0 t)) (u' * b'⁻¹) (b x) :=
    HasDerivAt.comp (b x) (by rwa [gx]) hg
  have eq : q =ᶠ[𝓝 (b x)] fun t => u (hb.localInverse b b' x h0 t) := by
    filter_upwards [hs.eventually_right_inverse, hs.localInverse_tendsto.eventually e] with t h1 h2
    exact (congrArg q h1).symm.trans h2
  rw [logDeriv_apply, (hc.congr_of_eventuallyEq eq).deriv, e.self_of_nhds]

theorem energyLimit : EnergyLimit := by
  intro X g c D P d _ h i l x hx hD hP
  have hx' := Ioo_subset_Icc_self hx
  have mb := mem g hx'
  obtain ⟨M, hM⟩ := g.size
  obtain ⟨C, hC⟩ := g.coupling
  obtain ⟨a, a0, ha⟩ := g.rate
  have re {f : ℕ → ℂ → ℂ} {k : ℂ → ℂ} (t : TendstoLocallyUniformlyOn f k atTop (Metric.ball 0 X.R)) :
      Tendsto (fun j => (f j x).re) atTop (𝓝 (k x).re) := (Complex.continuous_re.tendsto _).comp (t.tendsto_at mb)
  have tF := re (h.F i l)
  have tP := re (h.FP i l)
  have tb := re (h.b i l)
  have tF' := re ((h.F i l).deriv (.of_forall fun j => (hM i _).1) Metric.isOpen_ball)
  have tP' := re ((h.FP i l).deriv (.of_forall fun j => (hM i _).2.1) Metric.isOpen_ball)
  have d0 : (d i l x).re ≠ 0 := (a0.trans_le (ge_of_tendsto' tb fun j => rate_le g ha i _ hx')).ne'
  have lim := ((((((tP'.mul tF).sub (tP.mul tF')).div (tF.pow 2) (pow_ne_zero 2 hD)).mul (tb.inv₀ d0)).div (tP.div tF hD)
    (div_ne_zero hP hD)).const_mul (-(3 / (4 * Real.pi ^ 2)))).div_const (X.V i)
  have e1 : logDeriv (fun y : ℝ => (P i l y).re / (D i l y).re) x / (d i l x).re =
      ((deriv (P i l) x).re * (D i l x).re - (P i l x).re * (deriv (D i l) x).re) / (D i l x).re ^ 2 * (d i l x).re⁻¹ /
        ((P i l x).re / (D i l x).re) := by
    rw [logDeriv_apply, ((deriv_re (h.holo i l).2.1 mb).div (deriv_re (h.holo i l).1 mb) hD).deriv, div_eq_mul_inv, div_mul_eq_mul_div]
  rw [e1]
  refine lim.congr fun j => ?_
  let N := c j + l * X.K
  have hb : HasStrictDerivAt (fun y : ℝ => (X.b i N y).re) (deriv (X.b i N) x).re x :=
    ((((hC i N).1.analyticAt (Metric.isOpen_ball.mem_nhds mb)).contDiffAt (n := 1)).hasStrictDerivAt le_rfl).real_of_complex
  have q := logDeriv_of_comp (q := X.q i N) hb (a0.trans_le (rate_le g ha i N hx')).ne'
    ((deriv_re (hM i N).2.1 mb).div (deriv_re (hM i N).1 mb) (g.real i N x hx').2.1.ne')
    (by filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy using g.ratio i N y hy)
  unfold Model.en
  rw [show c j + l * X.K = N from rfl, q]
  rfl

example : EnergyLimit := energyLimit

end Recon.Family
#print axioms Recon.Family.energyLimit
