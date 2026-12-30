import SelectedSector.AlignedLevels

/-! Occupied trajectory (4) in both directions. The equation at a
fine input uses precisely the trial vector at the given depth. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03FitReality948
open ActualU03UniformFit948 ActualU03TrajectoryResponse948

variable {n : ℕ} (P : OriginalFit n) (b : Trial n)

def predicted (j : Fin n) : ℂ := b j.succ + P.m j.val - P.delta b j.val

def consecutive : Prop := ∀ j : Fin n, b j.castSucc = predicted P b j

theorem consecutive_iff (z : ℂ) :
    phi P.c z P.delta b = b ↔ b 0 = P.x + z ∧ consecutive P b := by
  constructor
  · intro h
    exact ⟨actual_fit_initial P.x P.m z P.delta b h,actual_adjacent P.x P.m z P.delta b h⟩
  · rintro ⟨h₀,h⟩
    funext s
    induction s using Fin.induction with
    | zero => simpa [phi,OriginalFit.c,centers] using h₀.symm
    | succ j ih =>
      have he := h j
      unfold predicted at he
      simp only [phi,OriginalFit.c,centers,Fin.val_succ,show j.castSucc.val = j.val from rfl,
        Finset.sum_range_succ] at ih ⊢
      linear_combination ih + he

theorem consecutive_solved {z : ℂ} (hz : ‖z‖ ≤ P.r 0/8) :
    consecutive P (solved P z) :=
  ((consecutive_iff P (solved P z) z).mp (solved_spec P z hz).2).2

theorem consecutive_unique {z : ℂ} (hz : ‖z‖ ≤ P.r 0/8)
    (hb : b ∈ box P.c P.R) (h₀ : b 0 = P.x + z) (h : consecutive P b) :
    b = solved P z :=
  (actual_fit P z hz).unique ⟨hb,(consecutive_iff P b z).mpr ⟨h₀,h⟩⟩ (solved_spec P z hz)

#print axioms XuGap.SelectedSector.predicted
#print axioms XuGap.SelectedSector.consecutive
#print axioms XuGap.SelectedSector.consecutive_iff
#print axioms XuGap.SelectedSector.consecutive_solved
#print axioms XuGap.SelectedSector.consecutive_unique
end XuGap.SelectedSector
