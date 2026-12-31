import SlopeSelection.Compact
import Recon.Proof.AnalyticMoment

/-! The same exceptional-mass constant works for every input
subsequence and every extraction. Adapted from Recon.Family.limitMoment
with its quantifiers moved outside the choice of a subsequence. -/

noncomputable section

open Filter Topology Set MeasureTheory
open scoped BigOperators ENNReal Interval ComplexConjugate

namespace SlopeSelection

open LatticeGap LatticeDag LatticeDag.Energy

variable {X : Model}

open Recon.Family

variable {c : ℕ → ℕ} {D P d : ℕ → ℕ → ℂ → ℂ}

theorem raw_F (s : Raw X c D P d) (i : ℕ) :
    TendstoLocallyUniformlyOn (fun j => X.F i (c j)) (D i 0) atTop (Metric.ball 0 X.R) := by
  simpa using s.F i 0

theorem raw_P (s : Raw X c D P d) (i : ℕ) :
    TendstoLocallyUniformlyOn (fun j => X.FP i (c j)) (P i 0) atTop (Metric.ball 0 X.R) := by
  simpa using s.FP i 0

theorem raw_b (s : Raw X c D P d) (i : ℕ) :
    TendstoLocallyUniformlyOn (fun j => deriv (X.b i (c j))) (d i 0) atTop (Metric.ball 0 X.R) := by
  simpa using s.b i 0

theorem retain_point (h : Facts X) {U : ℕ → ℂ → ℂ} {u : ℂ → ℂ} {A : ℝ}
    (t : TendstoLocallyUniformlyOn U u atTop (Metric.ball 0 X.R))
    (a : DifferentiableOn ℂ u (Metric.ball 0 X.R))
    (p : ∀ j, ∃ y : ℝ, |y| ≤ X.R/8 ∧ A ≤ ‖U j y‖) :
    ∃ y : ℝ, |y| ≤ X.R/8 ∧ A ≤ ‖u y‖ := by
  choose v b k using p
  obtain ⟨y,hy,e⟩ := Recon.FamLim.limit v fun j => abs_le.mp (b j)
  have bd := abs_le.mpr hy
  exact ⟨y,bd,ge_of_tendsto' (Recon.FamLim.moving t a (to_ball h bd) e).norm k⟩

def deficit (X : Model) (D : ℕ → ℕ → ℂ → ℂ) (i : ℕ) (x : ℝ) :=
  -(Real.log ‖D i 0 x‖ / X.V i)

def Rare (X : Model) (θ : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ {c D P d}, Raw X c D P d → ∀ i, ∫⁻ x in Icc X.lo X.hi,
    ENNReal.ofReal (Real.exp (θ * deficit X D i x)) ≤ C

theorem moment (g : Facts X) : ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ Rare X θ C := by
  obtain ⟨M,bd⟩ := g.size
  obtain ⟨A,ha⟩ := g.point
  obtain ⟨θ,hθ,C,hC,t⟩ := Recon.analyticMoment X.R g.R M A
  refine ⟨θ,hθ,C,hC,?_⟩
  intro c D P d s i
  have bound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) X.R) :
      ‖D i 0 z‖ ≤ Real.exp (M*X.V i) :=
    le_of_tendsto' ((raw_F s i).tendsto_at hz).norm fun j => ((bd i _).2.2 _ hz).1
  have p := retain_point g (raw_F s i) (s.holo i 0).1 (fun j => ha i (c j))
  exact (lintegral_mono_set (Icc_subset_Icc (by linarith [g.lo,g.R]) g.hi)).trans
    (t _ (vpos g i) _ (s.holo i 0).1 bound p)

theorem deficit_meas (g : Facts X) (s : Raw X c D P d) (i : ℕ) :
    AEMeasurable (deficit X D i) (volume.restrict (Icc X.lo X.hi)) := by
  have b : ContinuousOn (fun x : ℝ => D i 0 x) (Icc X.lo X.hi) :=
    (s.holo i 0).1.continuousOn.comp Complex.continuous_ofReal.continuousOn
      (fun _ hx => inside g hx)
  exact ((Real.measurable_log.comp_aemeasurable (b.norm.aemeasurable measurableSet_Icc)).div
    aemeasurable_const).neg

end SlopeSelection

#print axioms SlopeSelection.raw_F
#print axioms SlopeSelection.raw_P
#print axioms SlopeSelection.raw_b
#print axioms SlopeSelection.retain_point
#print axioms SlopeSelection.moment
#print axioms SlopeSelection.deficit_meas
