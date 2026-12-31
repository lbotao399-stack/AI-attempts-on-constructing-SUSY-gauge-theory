import TrialShift.Interval

/-! A finite two-trial test. The estimates need neither exact fixed points as samples nor a shared choice of state space. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {m : ℕ} {G : Type*} {l h C : ℝ}

/-- Directly computable from two reset walks and their stationary centres. -/
def passes (l h C : ℝ) (P : OriginalFit n) (T : TrialSource n E) (v : Trial n)
    (Q : OriginalFit m) (U : TrialSource m G) (w : Trial m) : Prop :=
  budget l h C (top (push P T (target l h C) v)) (top (push Q U (mid l h) w))
    (cost P T (target l h C) v) (cost Q U (mid l h) w)

theorem shift (P : OriginalFit n) (T : TrialSource n E) (v : Trial n)
    (Q : OriginalFit m) (U : TrialSource m G) (w : Trial m)
    (κ : ℝ) (hc : 0 ≤ C) (hp : fits P l h) (hq : fits Q l h)
    (dp : FittedCoupling.Matches P T.delta) (dq : FittedCoupling.Matches Q U.delta)
    (hv : v ∈ box P.c P.R) (hw : w ∈ box Q.c Q.R) (k : passes l h C P T v Q U w)
    {x : ℝ} (hx : x ∈ Icc (l+C) h) :
    ∃ y ∈ Icc (x-C) x, bare P κ x = bare Q κ y :=
  bracket hc k (fun a h => predict P T dp hv κ _ a (hp _ h))
    (fun b h => predict Q U dq hw κ _ b (hq _ h)) (on_window Q U dq κ hq) hx

theorem top_error (P : OriginalFit n) (T : TrialSource n E) (v : Trial n) (t : ℝ) :
    |top (push P T t v) - top v| ≤ cost P T t v := by
  unfold cost top
  rw [← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (norm_le_pi_norm (push P T t v - v) (Fin.last n))

/-- Simpler test using the input top values. -/
theorem before (P : OriginalFit n) (T : TrialSource n E) (v : Trial n)
    (Q : OriginalFit m) (U : TrialSource m G) (w : Trial m)
    (k : 399 * |top v - top w| +
        400 * (cost P T (target l h C) v + cost Q U (mid l h) w) + (h-l) ≤ 200*C) :
    passes l h C P T v Q U w := by
  have a := abs_le.mp (top_error P T v (target l h C))
  have b := abs_le.mp (top_error Q U w (mid l h))
  have d := abs_le.mp (show |top v - top w| ≤ |top v - top w| from le_rfl)
  unfold passes budget
  rcases le_total (top (push P T (target l h C) v)) (top (push Q U (mid l h) w)) with j | j
  · rw [abs_of_nonpos (sub_nonpos.mpr j)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr j)]
    linarith

end TrialShift

#print axioms TrialShift.shift
#print axioms TrialShift.top_error
#print axioms TrialShift.before
