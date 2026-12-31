import XuGap.ActualU03FitBounds948
import FittedCoupling.Trial

/-! One evaluation of the finite reset at a trial vector. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

/-- One application of the original update. No solved coupling is used. -/
def push (P : OriginalFit n) (T : TrialSource n E) (t : ℝ) (v : Trial n) : Trial n :=
  phi P.c (t : ℂ) T.delta v

def cost (P : OriginalFit n) (T : TrialSource n E) (t : ℝ) (v : Trial n) : ℝ :=
  ‖push P T t v - v‖

def top (v : Trial n) : ℝ := (v (Fin.last n)).re

/-- The bare shift is common to the two boxes. -/
def bare (P : OriginalFit n) (κ x : ℝ) : ℝ := top (solved P (x : ℂ)) - 2*κ

theorem translated (P : OriginalFit n) (T : TrialSource n E)
    (m : FittedCoupling.Matches P T.delta) {v : Trial n} (hv : v ∈ box P.c P.R)
    (t x : ℝ) :
    phi P.c (x : ℂ) P.delta v = push P T t v + fun _ => ((x : ℂ) - t) := by
  rw [FittedCoupling.phi_on_box P m _ hv]
  funext s
  simp only [push, phi, Pi.add_apply]
  abel

theorem predict_norm (P : OriginalFit n) (T : TrialSource n E)
    (m : FittedCoupling.Matches P T.delta) {v : Trial n} (hv : v ∈ box P.c P.R)
    (t x : ℝ) (hx : |x| ≤ P.r 0/8) :
    399 * ‖solved P x - (push P T t v + fun _ => ((x : ℂ) - t))‖ ≤
      cost P T t v + |x-t| := by
  have hx' : ‖(x : ℂ)‖ ≤ P.r 0/8 := by simpa using hx
  obtain ⟨hg, he⟩ := solved_spec P x hx'
  have h := actual_lip P x _ hg _ hv
  rw [he, translated P T m hv t x] at h
  let u : Trial n := fun _ => ((x : ℂ) - t)
  have hu : ‖u‖ ≤ |x-t| := by
    apply (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2
    intro s
    simp [u, ← Complex.ofReal_sub]
  have a : ‖push P T t v + u - v‖ ≤ cost P T t v + |x-t| := by
    rw [add_sub_right_comm]
    exact (norm_add_le _ _).trans (add_le_add le_rfl hu)
  have b := dist_triangle (solved P x) (push P T t v + u) v
  simp only [dist_eq_norm] at b
  change ‖solved P x - (push P T t v + u)‖ ≤ (1/400:ℝ) * ‖solved P x - v‖ at h
  change 399 * ‖solved P x - (push P T t v + u)‖ ≤ _
  linarith only [h, a, b]

theorem predict (P : OriginalFit n) (T : TrialSource n E)
    (m : FittedCoupling.Matches P T.delta) {v : Trial n} (hv : v ∈ box P.c P.R)
    (κ t x : ℝ) (hx : |x| ≤ P.r 0/8) :
    399 * |bare P κ x - (top (push P T t v) - 2*κ + (x-t))| ≤
      cost P T t v + |x-t| := by
  let u := solved P x - (push P T t v + fun _ => ((x : ℂ) - t))
  have a := (Complex.abs_re_le_norm (u (Fin.last n))).trans (norm_le_pi_norm u (Fin.last n))
  have b : bare P κ x - (top (push P T t v) - 2*κ + (x-t)) = (u (Fin.last n)).re := by
    simp only [bare, top, u, Pi.sub_apply, Pi.add_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.add_re]
    ring
  rw [b]
  exact le_trans (mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 399))
    (predict_norm P T m hv t x hx)

end TrialShift

#print axioms TrialShift.translated
#print axioms TrialShift.predict_norm
#print axioms TrialShift.predict
