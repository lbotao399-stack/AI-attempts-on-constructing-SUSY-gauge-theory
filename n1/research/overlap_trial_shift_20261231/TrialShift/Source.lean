import TrialShift.Predict

/-! Build the original fit from the local records of #2119. No holomorphy assumption on an assembled history. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

open XuGap.ActualU03Ray948 XuGap.ActualU03CauchyLine948 FittedCoupling

namespace TrialShift

variable {n : ℕ} {E : Type*}

/-- The numerical part of an original fitted packet. -/
structure Scale (n : ℕ) where
  x : ℂ
  m : ℕ → ℂ
  r : ℕ → ℝ
  d : ℕ → ℝ
  pos : ∀ s, 0 < r s
  mono : ∀ i j : ℕ, i ≤ j → r i ≤ r j
  nonnegD : ∀ j, 0 ≤ d j
  step : ∀ s : Fin (n+1), ∑ j ∈ Finset.range s.val, d j ≤ (r s - r 0)/4
  sum : ∀ s : Fin (n+1), ∑ j ∈ Finset.range s.val, d j / r (j+1) ≤ 1/400

def Scale.c (P : Scale n) : Trial n := fun s => centers P.x P.m s.val

def Scale.R (P : Scale n) (s : Fin (n+1)) := P.r s.val

theorem closed_inside (P : Scale n) (j : ℕ)
    {b b' : Trial n} (hb : b ∈ box P.c P.R) (hb' : b' ∈ box P.c P.R)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (ne : b' ≠ b) :
    closure (ball (t:ℂ) (P.r (j+1)/‖b'-b‖)) ⊆
      {z | ray b b' z ∈ tailBox j P.c P.R} := by
  intro z hz s hs
  have hn : 0 < ‖b'-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have hm := closure_ball_subset_closedBall hz
  rw [mem_closedBall, dist_eq_norm, le_div_iff₀ hn] at hm
  have a := ray_tail_inside P.c P.R b b' hb hb' t ht _ _ s hm
    (P.mono _ _ hs) (P.pos s.val)
  rwa [add_sub_cancel] at a

variable [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
    [CompleteSpace E] [NormedStarGroup E]

def native (P : Scale n) (S : Schedule E P.c P.R P.d)
    (T : TrialSource n E) (h : Presents S.toLocalArrays T) : OriginalFit n where
  x := P.x
  m := P.m
  r := P.r
  d := P.d
  delta := T.delta
  pos := P.pos
  mono := P.mono
  nonnegD := P.nonnegD
  step := P.step
  sum := P.sum
  bound := fun j hj v hv => (correction_point S h j hj v hv).1
  hol := by
    intro j hj b hb b' hb' t ht hn
    have a := (correction_line S h j hj b b').mono (closed_inside P j hb hb' ht hn)
    exact ⟨a.mono subset_closure, a.continuousOn⟩

theorem native_matches (P : Scale n) (S : Schedule E P.c P.R P.d)
    (T : TrialSource n E) (h : Presents S.toLocalArrays T) :
    Matches (native P S T h) T.delta := fun _ _ _ _ => rfl

end TrialShift

#print axioms TrialShift.closed_inside
#print axioms TrialShift.native_matches
