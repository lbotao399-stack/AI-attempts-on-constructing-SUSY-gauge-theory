import TrialShift.Budget

/-! The IVT uses continuity of the actual fixed point on the closed target interval. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

def fits (P : OriginalFit n) (l h : ℝ) : Prop :=
  ∀ x ∈ Icc l h, |x| ≤ P.r 0 / 8

theorem own_prediction (P : OriginalFit n) (T : TrialSource n E)
    (m : FittedCoupling.Matches P T.delta)
    (κ x y : ℝ) (hx : |x| ≤ P.r 0/8) (hy : |y| ≤ P.r 0/8) :
    399 * |bare P κ y - (bare P κ x + (y-x))| ≤ |y-x| := by
  obtain ⟨b,e⟩ := solved_spec P x (by simpa using hx)
  have h := predict P T m b κ x y hy
  have j : push P T x (solved P x) = solved P x :=
    (FittedCoupling.phi_on_box P m _ b).symm.trans e
  rw [cost, j, sub_self, norm_zero, zero_add] at h
  exact h

theorem on_window (P : OriginalFit n) (T : TrialSource n E)
    (m : FittedCoupling.Matches P T.delta) (κ : ℝ)
    {l h : ℝ} (f : fits P l h) : ContinuousOn (bare P κ) (Icc l h) := by
  refine (LipschitzOnWith.of_dist_le_mul (K := (400/399 : NNReal)) fun x hx y hy => ?_).continuousOn
  rw [Real.dist_eq, Real.dist_eq]
  push_cast
  have a := own_prediction P T m κ y x (f y hy) (f x hx)
  have b := abs_le.mp (show |bare P κ x - (bare P κ y + (x-y))| ≤
      |bare P κ x - (bare P κ y + (x-y))| from le_rfl)
  rw [abs_le]
  constructor <;> linarith [le_abs_self (x-y), neg_le_abs (x-y)]

theorem bracket {A B : ℝ → ℝ} {l h C p q u w κ : ℝ} (hc : 0 ≤ C)
    (k : budget l h C p q u w)
    (a : ∀ x ∈ Icc l h, 399 * |A x - (p - 2*κ + (x-target l h C))| ≤ u + |x-target l h C|)
    (b : ∀ y ∈ Icc l h, 399 * |B y - (q - 2*κ + (y-mid l h))| ≤ w + |y-mid l h|)
    (con : ContinuousOn B (Icc l h))
    {x : ℝ} (hx : x ∈ Icc (l+C) h) :
    ∃ y ∈ Icc (x-C) x, A x = B y := by
  have xy : x-C ≤ x := sub_le_self x hc
  have sub : Icc (x-C) x ⊆ Icc l h := Icc_subset_Icc (by linarith [hx.1]) hx.2
  have fx := sub (right_mem_Icc.mpr xy)
  have fy := sub (left_mem_Icc.mpr xy)
  have slope (y : ℝ) (hy : y ∈ Icc l h) :=
    abs_le.mp (error k hx.1 hx.2 hy.1 hy.2 (a x fx) (b y hy))
  have g : A x ∈ Icc (B (x-C)) (B x) :=
    ⟨by linarith [(slope _ fy).1], by linarith [(slope _ fx).2]⟩
  obtain ⟨y,hy,eq⟩ := intermediate_value_Icc xy (con.mono sub) g
  exact ⟨y,hy,eq.symm⟩

end TrialShift

#print axioms TrialShift.own_prediction
#print axioms TrialShift.on_window
#print axioms TrialShift.bracket
