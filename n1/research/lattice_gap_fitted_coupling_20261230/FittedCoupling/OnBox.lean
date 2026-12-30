import FittedCoupling.Flow
import XuGap.ActualU03UniformFit948

/-!
# On-box identification with a fitted packet

An update can be extended by zero off its open domain. Only on-box
agreement is needed to identify the physical fixed point. The entire
state is then tested on the same holomorphic family.
-/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitReality948
open XuGap.ActualU03CauchyLine948 XuGap.ActualU03TrajectoryPacket948
open XuGap.ActualU03UniformFit948

namespace FittedCoupling

variable {n : ℕ} {Δ : Trial n → ℕ → ℂ}

/-- Identify only the entries that can occur in a trial sum. -/
def Matches (P : OriginalFit n) (Δ : Trial n → ℕ → ℂ) : Prop :=
  ∀ j < n, ∀ b ∈ box P.c P.R, P.delta b j = Δ b j

theorem matches_of_tail (P : OriginalFit n)
    (h : ∀ j < n, ∀ b ∈ tailBox j P.c P.R, P.delta b j = Δ b j) : Matches P Δ := by
  intro j hj b hb
  apply h j hj b
  intro s _
  have hp : 0 < P.R s := P.pos _
  exact (hb s).trans_lt (by linarith)

theorem phi_on_box (P : OriginalFit n) (h : Matches P Δ) (z : ℂ)
    {b : Trial n} (hb : b ∈ box P.c P.R) :
    phi P.c z P.delta b = phi P.c z Δ b := by
  funext s
  apply congrArg (fun v => P.c s + z + v)
  exact Finset.sum_congr rfl fun j hj =>
    h j ((Finset.mem_range.mp hj).trans_le (Nat.le_of_lt_succ s.isLt)) b hb

/-- The solution for any permitted extension is precisely the unique
on-box solution of the raw physical recurrence. -/
theorem same_solution (P : OriginalFit n) (h : Matches P Δ) (z : ℂ)
    (hz : ‖z‖ ≤ P.r 0 / 8) (b : Trial n) :
    b ∈ box P.c P.R ∧ phi P.c z Δ b = b ↔ b = solved P z := by
  have hs := solved_spec P z hz
  constructor
  · rintro ⟨hb, he⟩
    exact (actual_fit P z hz).unique ⟨hb, (phi_on_box P h z hb).trans he⟩ hs
  · rintro rfl
    exact ⟨hs.1, (phi_on_box P h z hs.1).symm.trans hs.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [StarAddMonoid E]
  [CompleteSpace E] [NormedStarGroup E]

/-- A holomorphic fitted trial gives admissible holomorphic *states*.
The holomorphy of the trial itself is a separate upstream result. -/
theorem fitted_states (P : OriginalFit n) {S : Schedule E P.c P.R P.d}
    {a : Trial n → Fin (n+1) → E} (h : Follows S a Δ)
    (hd : DifferentiableOn ℂ (solved P) (targetDisk P)) (s : Fin (n+1)) :
    Tracks (targetDisk P) (S.room s).domain (fun z => a (solved P z) s)
      (fun z => a (conjugate (solved P z)) s) := by
  apply box_states h (fun t => P.pos t.val) isOpen_ball hd _ s
  intro z hz
  exact (solved_spec P z (mem_ball_zero_iff.mp hz).le).1

end FittedCoupling

#print axioms FittedCoupling.matches_of_tail
#print axioms FittedCoupling.phi_on_box
#print axioms FittedCoupling.same_solution
#print axioms FittedCoupling.fitted_states
