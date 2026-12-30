import SelectedSector.ScaleBudget
import XuGap.ActualU03FitReality948

/-! Line tests on the enlarged *finer* box of Occupied trajectory
§2. No condition is imposed outside this open domain. Extend by
zero only to give the globally typed correction in OriginalFit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03RadiusBudget948 ActualU03SuperlogDelay948
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03Ray948
open ActualU03FitReality948 ActualU03CauchyLine948
open Metric

variable {n : ℕ} {c : Trial n} {r : Fin (n+1) → ℝ} {j : ℕ}

theorem conjugate_tail (hc : conjugate c = c) {b : Trial n}
    (hb : b ∈ tailBox j c r) : conjugate b ∈ tailBox j c r := by
  intro s hs
  have he : star (c s) = c s := congrFun hc s
  change ‖star (b s)-c s‖ < 3*r s
  rw [← he,← star_sub,norm_star]
  exact hb s hs

theorem conjugate_tail_iff (hc : conjugate c = c) (b : Trial n) :
    conjugate b ∈ tailBox j c r ↔ b ∈ tailBox j c r := by
  refine ⟨fun h => ?_,conjugate_tail hc⟩
  have e : conjugate (conjugate b) = b := by
    funext s
    exact star_star (b s)
  rw [← e]
  exact conjugate_tail hc h

theorem ray_closed_inside (hr : ∀ s, 0 < r s) {R : ℝ}
    (hlt : ∀ s : Fin (n+1), j < s.val → R ≤ r s)
    {b b' : Trial n} (hb : b ∈ box c r) (hb' : b' ∈ box c r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hne : b' ≠ b) :
    closedBall (t:ℂ) (R/‖b'-b‖) ⊆ {z | ray b b' z ∈ tailBox j c r} := by
  intro z hz s hs
  have hd : 0 < ‖b'-b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h := (le_div_iff₀ hd).mp (show ‖z-(t:ℂ)‖ ≤ R / ‖b'-b‖ by
    simpa only [mem_closedBall,dist_eq_norm] using hz)
  simpa only [show (t:ℂ) + (z-(t:ℂ)) = z by abel] using
    ray_tail_inside c r b b' hb hb' t ht (z-(t:ℂ)) R s h (hlt s hs) (hr s)

structure TrialCorrection (n : ℕ) (c : Trial n) (r : Fin (n+1) → ℝ) (d : ℕ → ℝ) where
  delta : Trial n → ℕ → ℂ
  bound : ∀ j < n, ∀ b ∈ tailBox j c r, ‖delta b j‖ ≤ d j
  real : ∀ j < n, ∀ b ∈ tailBox j c r, delta (conjugate b) j = star (delta b j)
  line : ∀ j < n, ∀ b b' : Trial n,
    DifferentiableOn ℂ (fun z => delta (ray b b' z) j)
      {z | ray b b' z ∈ tailBox j c r}

variable {d : ℕ → ℝ} (D : TrialCorrection n c r d)

open Classical in
def TrialCorrection.extended (b : Trial n) (j : ℕ) : ℂ :=
  if j < n ∧ b ∈ tailBox j c r then D.delta b j else 0

theorem TrialCorrection.same {b : Trial n} (hj : j < n) (hb : b ∈ tailBox j c r) :
    D.extended b j = D.delta b j := if_pos ⟨hj,hb⟩

theorem TrialCorrection.reflected (hc : conjugate c = c) (b : Trial n) (j : ℕ) :
    D.extended (conjugate b) j = star (D.extended b j) := by
  by_cases h : j < n ∧ b ∈ tailBox j c r
  · rw [D.same h.1 (conjugate_tail hc h.2),D.same h.1 h.2,D.real _ h.1 _ h.2]
  · have h' : ¬(j < n ∧ conjugate b ∈ tailBox j c r) :=
      fun p => h ⟨p.1,(conjugate_tail_iff hc b).mp p.2⟩
    rw [extended,extended,if_neg h',if_neg h,star_zero]

theorem TrialCorrection.disk (hr : ∀ s, 0 < r s) {R : ℝ} (hj : j < n)
    (hlt : ∀ s : Fin (n+1), j < s.val → R ≤ r s)
    {b b' : Trial n} (hb : b ∈ box c r) (hb' : b' ∈ box c r)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hne : b' ≠ b) :
    DiffContOnCl ℂ (fun z => D.extended (ray b b' z) j)
      (ball (t:ℂ) (R/‖b'-b‖)) := by
  exact ((D.line _ hj b b').congr (fun _ h => D.same hj h)).diffContOnCl_ball
    (ray_closed_inside hr hlt hb hb' ht hne)

#print axioms XuGap.SelectedSector.conjugate_tail
#print axioms XuGap.SelectedSector.conjugate_tail_iff
#print axioms XuGap.SelectedSector.ray_closed_inside
#print axioms XuGap.SelectedSector.TrialCorrection
#print axioms XuGap.SelectedSector.TrialCorrection.extended
#print axioms XuGap.SelectedSector.TrialCorrection.same
#print axioms XuGap.SelectedSector.TrialCorrection.reflected
#print axioms XuGap.SelectedSector.TrialCorrection.disk
end XuGap.SelectedSector
