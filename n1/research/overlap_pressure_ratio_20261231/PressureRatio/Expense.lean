import PressureRatio.Scale

/-! Take a uniform exponential moment of the diagonal deficit at every cutoff limit. This is the analytic moment estimate of RealSlopes.Moments with a varying diagonal witness. -/

noncomputable section

open Filter Topology Set MeasureTheory Function
open scoped ENNReal
open VacuumShare LatticeGap LatticeDag LatticeDag.Energy SlopeSelection RealSlopes FirstPeriod TrialShift

namespace PressureRatio

variable {X : Model} {u : ℕ → ℝ} {t x H r e : ℝ} {i : ℕ} {c : ℕ → ℕ}

open Recon.Family

def RareAt (X : Model) (u : ℕ → ℝ) (θ : ℝ) (C : ℝ≥0∞) : Prop :=
  ∀ i, ∀ {c D P}, PairLimit (row X (u i)) c D P → ∫⁻ x in Icc X.lo X.hi,
    ENNReal.ofReal (Real.exp (θ * deficit X D i x)) ≤ C

theorem moment (g : Input X u) :
    ∃ θ > 0, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ RareAt X u θ C := by
  obtain ⟨M,bd⟩ := row_sizes g.raw
  obtain ⟨A,ha⟩ := panel_points g
  obtain ⟨θ,hθ,C,hC,t⟩ := Recon.analyticMoment X.R g.raw.R M A
  refine ⟨θ,hθ,C,hC,?_⟩
  intro i c D P s
  have bound (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) X.R) :
      ‖D i 0 z‖ ≤ Real.exp (M*X.V i) :=
    le_of_tendsto' ((real_F s i).tendsto_at hz).norm fun _ =>
      ((bd _ (g.wt.pos i) (g.wt.small i) i _).2.2 _ hz).1
  have p := real_retain_point (at_row g i) (real_F s i) (s.holo i 0).1 (A := Real.exp (-(A*X.V i))) (by
    intro j
    obtain ⟨x,hx,_,a⟩ := ha i (c j)
    refine ⟨x,?_,a⟩
    rw [abs_of_nonneg (g.raw.lo.trans hx.1)]
    exact hx.2.trans g.raw.hi)
  exact (lintegral_mono_set (Icc_subset_Icc (by linarith [g.raw.lo,g.raw.R]) g.raw.hi)).trans
    (t _ (zero_lt_one.trans_le (g.raw.volume_one i)) _ (s.holo i 0).1 bound p)

theorem expense (g : Input X u) {θ : ℝ} {C : ℝ≥0∞} (hc : C ≠ ∞)
    (h : RareAt X u θ C) (i : ℕ) {D P} (s : PairLimit (row X (u i)) c D P) :
    IntegrableOn (fun x => Real.exp (θ * deficit X D i x)) (Icc X.lo X.hi) ∧
    (∫ x in Icc X.lo X.hi, Real.exp (θ * deficit X D i x)) ≤ C.toReal := by
  have m : AEStronglyMeasurable (fun x => Real.exp (θ * deficit X D i x))
      (volume.restrict (Icc X.lo X.hi)) :=
    (aemeasurable_const.mul (real_deficit_meas (at_row g i) s i)).exp.aestronglyMeasurable
  have p : 0 ≤ᶠ[ae (volume.restrict (Icc X.lo X.hi))]
      (fun x => Real.exp (θ * deficit X D i x)) := .of_forall fun _ => (Real.exp_pos _).le
  refine ⟨⟨m,(hasFiniteIntegral_iff_ofReal p).2 ((h i s).trans_lt hc.lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p m]
  exact ENNReal.toReal_mono hc (h i s)

end PressureRatio

#print axioms PressureRatio.moment
#print axioms PressureRatio.expense
