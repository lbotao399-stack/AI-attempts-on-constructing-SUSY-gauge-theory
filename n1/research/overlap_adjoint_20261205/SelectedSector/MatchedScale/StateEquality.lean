import SelectedSector.PairedMatching

/-! The shared state equality follows for any two realized walks
with the same microscopic coupling, including depth zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03FitReality948
open ActualU03UniformFit948 ActualU03TrajectoryResponse948

variable {X U : Type*} {M : Plateaus} {i n K l : ℕ} {κ : ℝ}
variable {H : RawHistory X U} {P : OriginalFit n} {Q : OriginalFit (n+K)}


structure RawHistory.walk (H : RawHistory X U) (M : Plateaus) (κ : ℝ)
    (i : ℕ) (b : Trial n) (Y : Fin (n+1) → X) : Prop where
  start : Y (Fin.last n) = H.initial (M.sites i n) (b (Fin.last n) - 2 * (κ:ℂ))
  pass : ∀ j : Fin n, (M.atStep H.step i n j.val).transition (Y j.succ) (b j.succ)
    (Y j.castSucc) (b j.castSucc)

theorem RawHistory.realize (hc : conjugate P.c = P.c)
    (hd : ∀ b j, P.delta (conjugate b) j = star (P.delta b j))
    (hP : H.computes M κ i P) {t : ℝ} (ht : |t| ≤ P.r 0/8) :
    ∃ Y, H.walk M κ i (solved P t) Y := by
  have hz : ‖(t:ℂ)‖ ≤ P.r 0/8 := by simpa using ht
  have hf := consecutive_solved P hz
  obtain ⟨Y,hY,sY⟩ := hP _ (solved_spec P t hz).1 (solved_real P hc hd ht)
  refine ⟨Y,hY,fun j => ?_⟩
  rw [hf j]
  exact sY j (fun k _ => hf k)

theorem RawHistory.identical (hl : M.L₁ = 3^l) {b : Trial n} {d : Trial (n+K)}
    {Y : Fin (n+1) → X} {Z : Fin (n+K+1) → X}
    (hp : H.walk M κ (i+l*K) b Y) (hq : H.walk M κ i d Z)
    (bare : b (Fin.last n) - 2 * (κ:ℂ) = d (Fin.last (n+K)) - 2 * (κ:ℂ))
    (s : Fin (n+1)) : Y s = Z (sharedLevel K s) ∧ b s = d (sharedLevel K s) := by
  induction s using Fin.reverseInduction with
  | last =>
    rw [shared_last,hp.start,hq.start,M.sites_shift hl,Nat.add_comm K n,bare]
    exact ⟨rfl,sub_left_inj.mp bare⟩
  | cast j ih =>
    have a := hp.pass j
    have c := hq.pass (sharedStep K j)
    rw [shared_succ,shared_cast] at c
    rw [M.atStep_shift hl,ih.1,ih.2] at a
    exact PairedStep.unique _ a c

#print axioms XuGap.SelectedSector.RawHistory.walk
#print axioms XuGap.SelectedSector.RawHistory.realize
#print axioms XuGap.SelectedSector.RawHistory.identical
end XuGap.SelectedSector
