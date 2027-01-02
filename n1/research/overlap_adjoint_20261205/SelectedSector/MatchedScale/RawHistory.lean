import SelectedSector.PairedStep
import SelectedSector.Consecutive
import SelectedSector.SharedMesh

/-! Division periods §§1–2. Only ask for the transition of the full
paired ket once all *finer* trial equations hold. No comparison of
two decompositions of exceptional coefficients occurs here. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open ActualU03FixedTrajectory948 ActualU03TrajectoryPacket948 ActualU03FitReality948
open ActualU03UniformFit948 ActualU03TrajectoryResponse948

variable {X U : Type*} {M : Plateaus} {i n K l : ℕ} {κ : ℝ}

structure RawHistory (X U : Type*) where
  initial : ℕ → ℂ → X
  step : ℕ → ℕ → PairedStep X U

variable (H : RawHistory X U)

def RawHistory.computes (M : Plateaus) (κ : ℝ) (i : ℕ) (P : OriginalFit n) : Prop :=
  ∀ b ∈ box P.c P.R, conjugate b = b →
    ∃ state : Fin (n+1) → X,
      state (Fin.last n) = H.initial (M.sites i n) (b (Fin.last n) - 2 * (κ:ℂ)) ∧
      ∀ j : Fin n, (∀ k : Fin n, j.val < k.val → b k.castSucc = predicted P b k) →
        (M.atStep H.step i n j.val).transition (state j.succ) (b j.succ)
          (state j.castSucc) (predicted P b j)

def sharedStep (K : ℕ) (j : Fin n) : Fin (n+K) :=
  ⟨K+j.val,by omega⟩

theorem shared_cast (j : Fin n) :
    (sharedStep K j).castSucc = sharedLevel K j.castSucc := rfl

theorem shared_succ (j : Fin n) :
    (sharedStep K j).succ = sharedLevel K j.succ :=
  Fin.ext (by simp only [sharedStep,sharedLevel,Fin.val_succ]; omega)

theorem shared_last : sharedLevel K (Fin.last n) = Fin.last (n+K) :=
  Fin.ext (show K+n = n+K from Nat.add_comm _ _)

theorem restrict_real {b : Trial (n+K)} (hb : conjugate b = b) :
    conjugate (restrictFit n K b) = restrictFit n K b := by
  funext s
  exact congrFun hb (sharedLevel K s)

#print axioms XuGap.SelectedSector.RawHistory
#print axioms XuGap.SelectedSector.RawHistory.computes
#print axioms XuGap.SelectedSector.sharedStep
#print axioms XuGap.SelectedSector.shared_cast
#print axioms XuGap.SelectedSector.shared_succ
#print axioms XuGap.SelectedSector.shared_last
#print axioms XuGap.SelectedSector.restrict_real
end XuGap.SelectedSector
