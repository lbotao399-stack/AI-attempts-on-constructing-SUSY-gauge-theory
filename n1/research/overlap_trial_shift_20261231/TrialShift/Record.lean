import TrialShift.Pair
import TrialShift.Source

/-! The same finite reset supplies each fitted curve and its sample. Compare only real numbers from these curves. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

open FittedCoupling

namespace TrialShift

variable {n : ℕ} {E : Type*}

/-- State spaces may depend on both indices. The sample is fixed before
the displacement in the desired shift is quantified. -/
structure Sample (n : ℕ) where
  State : Type*
  fit : OriginalFit n
  source : TrialSource n State
  match_on : Matches fit source.delta
  trial : Trial n
  within_box : trial ∈ box fit.c fit.R

def Sample.value (A : Sample n) (t : ℝ) : ℝ := top (push A.fit A.source t A.trial)

def Sample.residual (A : Sample n) (t : ℝ) : ℝ := cost A.fit A.source t A.trial

def Sample.test {m : ℕ} (A : Sample n) (B : Sample m) (l h C : ℝ) : Prop :=
  budget l h C (A.value (target l h C)) (B.value (mid l h))
    (A.residual (target l h C)) (B.residual (mid l h))

/-- The real coupling is the microscopic end of this fit with the
original shift. This equation involves only one box at a time. -/
def Sample.reads (A : Sample n) (κ l h : ℝ) (f : ℝ → ℝ) : Prop :=
  fits A.fit l h ∧ ∀ x ∈ Icc l h,
    solved A.fit x (Fin.last n) = ((f x + 2*κ : ℝ) : ℂ)

theorem Sample.identify (A : Sample n) {κ l h : ℝ} {f : ℝ → ℝ} (r : A.reads κ l h f)
    {x : ℝ} (hx : x ∈ Icc l h) : bare A.fit κ x = f x := by
  rw [bare, top, r.2 x hx, Complex.ofReal_re, add_sub_cancel_right]

def from_schedule [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
    [CompleteSpace E] [NormedStarGroup E] (P : Scale n) (S : Schedule E P.c P.R P.d)
    (T : TrialSource n E) (h : Presents S.toLocalArrays T)
    (v : Trial n) (hv : v ∈ box P.c P.R) : Sample n :=
  ⟨E, native P S T h, T, native_matches P S T h, v, hv⟩

theorem Sample.compare {m : ℕ} (A : Sample n) (B : Sample m)
    {l h C κ : ℝ} {f g : ℝ → ℝ} (ra : A.reads κ l h f) (rb : B.reads κ l h g)
    (hc : 0 ≤ C) (k : A.test B l h C)
    {x : ℝ} (hx : x ∈ Icc (l+C) h) : ∃ y ∈ Icc (x-C) x, f x = g y := by
  obtain ⟨y,hy,e⟩ := shift A.fit A.source A.trial B.fit B.source B.trial κ hc ra.1 rb.1
    A.match_on B.match_on A.within_box B.within_box k hx
  rw [A.identify ra ⟨by linarith [hx.1], hx.2⟩,
    B.identify rb ⟨by linarith [hx.1, hy.1], hy.2.trans hx.2⟩] at e
  exact ⟨y,hy,e⟩

end TrialShift

#print axioms TrialShift.Sample.identify
#print axioms TrialShift.Sample.compare
