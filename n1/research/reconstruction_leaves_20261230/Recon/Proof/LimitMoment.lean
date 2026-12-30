import Recon.Proof.FamilyTools

/-! # The node `LimitMoment`: the limit of the vacuum is rarely small

The limit keeps the bound `e^{MV}` and the lower bound `e^{-AV}` at a limit of the points `y` of `Good.point`. So `AnalyticMoment` applies to it, and
it is not the zero function. -/

noncomputable section
open MeasureTheory Filter Set Topology
open scoped ENNReal
open LatticeDag.Energy

namespace Recon.Family
open Recon.FamLim

/-- A holomorphic function that is not zero has finitely many real zeros in a compact interval in the disk. -/
theorem finite_zeros {f : ℂ → ℂ} {R a b : ℝ} (h : DifferentiableOn ℂ f (Metric.ball 0 R)) (sub : ∀ x ∈ Icc a b, (x : ℂ) ∈ Metric.ball (0 : ℂ) R)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) (h0 : f z ≠ 0) : {x : ℝ | x ∈ Icc a b ∧ f x = 0}.Finite := by
  by_contra inf
  obtain ⟨x, hx, acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact inf isCompact_Icc fun x hx => hx.1
  rw [accPt_iff_frequently] at acc
  have t : Tendsto (fun y : ℝ => (y : ℂ)) (𝓝[≠] x) (𝓝[≠] (x : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun y hy e => hy (Complex.ofReal_injective e)
  have fr : ∃ᶠ y : ℝ in 𝓝[≠] x, f (y : ℂ) = 0 := frequently_nhdsWithin_iff.2 (acc.mono fun y hy => ⟨hy.2.2, hy.1⟩)
  exact h0 ((h.analyticOnNhd Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected
    (sub x hx) (t.frequently fr) hz)

theorem limitMoment : LimitMoment := by
  intro am X g c D P d _ h
  obtain ⟨M, hM⟩ := g.size
  obtain ⟨A, hA⟩ := g.point
  have bd (i l) : ∀ z ∈ Metric.ball (0 : ℂ) X.R, ‖D i l z‖ ≤ Real.exp (M * X.V i) := fun z hz =>
    le_of_tendsto' ((h.F i l).tendsto_at hz).norm fun j => ((hM i _).2.2 z hz).1
  have pt (i l) : ∃ y : ℝ, |y| ≤ X.R / 8 ∧ Real.exp (-(A * X.V i)) ≤ ‖D i l y‖ := by
    choose s hs hs' using fun j => hA i (c j + l * X.K)
    obtain ⟨y, hy, ty⟩ := limit s fun j => _root_.abs_le.1 (hs j)
    have hy' := _root_.abs_le.2 hy
    exact ⟨y, hy', ge_of_tendsto' (moving (h.F i l) (h.holo i l).1 (mem_ball g hy') ty).norm hs'⟩
  obtain ⟨θ, h0, C, hC, k⟩ := am X.R g.R M A
  refine ⟨⟨θ, h0, C, hC, fun i l => ?_⟩, fun i l => ?_⟩
  · exact (lintegral_mono_set (Icc_subset_Icc (by linarith [g.lo, g.R]) g.hi)).trans (k (X.V i) (g.V i) (D i l) (h.holo i l).1 (bd i l) (pt i l))
  · obtain ⟨y, hy, hy'⟩ := pt i l
    refine (finite_zeros (h.holo i l).1 (fun x hx => mem g hx) (mem_ball g hy) (norm_pos_iff.1 ((Real.exp_pos _).trans_le hy'))).subset
      fun x hx => ⟨hx.1, Complex.ext hx.2 ?_⟩
    exact tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp ((h.F i l).tendsto_at (mem g hx.1)))
      (tendsto_const_nhds.congr fun j => ((g.real i _ x hx.1).1).symm)

example : LimitMoment := limitMoment

end Recon.Family
#print axioms Recon.Family.limitMoment
