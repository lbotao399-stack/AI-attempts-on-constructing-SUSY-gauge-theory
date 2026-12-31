import RealSlopes.Pair
import SlopeSelection.Limits

/-! The lower readings and uniform exponential deficit moment require only the pair of limiting holomorphic functions. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped BigOperators ENNReal Interval ComplexConjugate
open LatticeGap LatticeDag LatticeDag.Energy SlopeSelection

namespace RealSlopes

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P : ℕ → ℕ → ℂ → ℂ}

theorem real_F (s : PairLimit X c D P) (i : ℕ) :
    TendstoLocallyUniformlyOn (fun j => X.F i (c j)) (D i 0) atTop (Metric.ball 0 X.R) := by
  simpa using s.F i 0

theorem real_P (s : PairLimit X c D P) (i : ℕ) :
    TendstoLocallyUniformlyOn (fun j => X.FP i (c j)) (P i 0) atTop (Metric.ball 0 X.R) := by
  simpa using s.FP i 0

theorem real_retain_point (h : RealData X) {U : ℕ → ℂ → ℂ} {u : ℂ → ℂ} {A : ℝ}
    (t : TendstoLocallyUniformlyOn U u atTop (Metric.ball 0 X.R))
    (a : DifferentiableOn ℂ u (Metric.ball 0 X.R))
    (p : ∀ j, ∃ y : ℝ, |y| ≤ X.R/8 ∧ A ≤ ‖U j y‖) :
    ∃ y : ℝ, |y| ≤ X.R/8 ∧ A ≤ ‖u y‖ := by
  choose v b k using p
  obtain ⟨y,hy,e⟩ := Recon.FamLim.limit v fun j => abs_le.mp (b j)
  have bd := abs_le.mpr hy
  exact ⟨y,bd,ge_of_tendsto' (Recon.FamLim.moving t a (real_to_ball h bd) e).norm k⟩

def real_Rare (X : Model) (θ : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ {c D P}, PairLimit X c D P → ∀ i, ∫⁻ x in Icc X.lo X.hi,
    ENNReal.ofReal (Real.exp (θ * deficit X D i x)) ≤ C

theorem real_moment (g : RealData X) : ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ real_Rare X θ C := by
  obtain ⟨M,bd⟩ := g.size
  obtain ⟨A,ha⟩ := g.point
  obtain ⟨θ,hθ,C,hC,t⟩ := Recon.analyticMoment X.R g.R M A
  refine ⟨θ,hθ,C,hC,?_⟩
  intro c D P s i
  have bound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) X.R) :
      ‖D i 0 z‖ ≤ Real.exp (M*X.V i) :=
    le_of_tendsto' ((real_F s i).tendsto_at hz).norm fun j => ((bd i _).2.2 _ hz).1
  have p := real_retain_point g (real_F s i) (s.holo i 0).1 (fun j => ha i (c j))
  exact (lintegral_mono_set (Icc_subset_Icc (by linarith [g.lo,g.R]) g.hi)).trans
    (t _ (real_vpos g i) _ (s.holo i 0).1 bound p)

theorem real_deficit_meas (g : RealData X) (s : PairLimit X c D P) (i : ℕ) :
    AEMeasurable (deficit X D i) (volume.restrict (Icc X.lo X.hi)) := by
  have b : ContinuousOn (fun x : ℝ => D i 0 x) (Icc X.lo X.hi) :=
    (s.holo i 0).1.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => real_inside g hx)
  exact ((Real.measurable_log.comp_aemeasurable (b.norm.aemeasurable measurableSet_Icc)).div
    aemeasurable_const).neg

end RealSlopes

#print axioms RealSlopes.real_F
#print axioms RealSlopes.real_P
#print axioms RealSlopes.real_retain_point
#print axioms RealSlopes.real_moment
#print axioms RealSlopes.real_deficit_meas
