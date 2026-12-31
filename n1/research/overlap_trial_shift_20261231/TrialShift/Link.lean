import TrialShift.Suffix

/-! One comparison along a common suffix. Each state may have its own representation. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {K : ℕ} {G : Type*}

def higher (K : ℕ) (j : Fin n) : Fin (n+K) := ⟨K+j.val, by omega⟩

def atLevel (T : TrialSource n E) (v : Trial n) (s : Fin (n+1)) :=
  T.array v (n-s.val)

theorem level_step (T : TrialSource n E) (v : Trial n) (j : Fin n) :
    atLevel T v j.castSucc = (T.reset j (v j.succ) (atLevel T v j.succ)).array := by
  simp only [atLevel, show j.castSucc.val = j.val from rfl, Fin.val_succ, actual_array_step,
    show n-(j.val+1) = n-1-j.val by omega]

theorem level_delta (T : TrialSource n E) (v : Trial n) (j : Fin n) :
    T.delta v j.val = (T.reset j (v j.succ) (atLevel T v j.succ)).Δ := by
  simp only [atLevel, Fin.val_succ, actual_delta_step,
    show n-(j.val+1) = n-1-j.val by omega]

theorem move_coarse (K : ℕ) (j : Fin n) :
    move K j.castSucc = (higher K j).castSucc := by rfl

theorem move_fine (K : ℕ) (j : Fin n) :
    move K j.succ = (higher K j).succ := by
  apply Fin.ext
  simp only [move, Fin.val_succ, higher]
  omega

variable (K : ℕ) (T : TrialSource n E) (U : TrialSource (n+K) G) (w : Trial (n+K))

/-- No quantification over other input couplings. -/
structure Propagates (R : Fin (n+1) → E → G → Prop) : Prop where
  first : R (Fin.last n) (T.startup (w (Fin.last (n+K)))) (U.startup (w (Fin.last (n+K))))
  next : ∀ j : Fin n, ∀ a b, R j.succ a b → R j.castSucc
    (T.reset j (w (move K j.succ)) a).array
    (U.reset (higher K j) (w (move K j.succ)) b).array

theorem along {R : Fin (n+1) → E → G → Prop} (h : Propagates K T U w R)
    (s : Fin (n+1)) : R s (atLevel T (suffix K w) s) (atLevel U w (move K s)) := by
  induction s using Fin.reverseInduction with
  | last =>
    simpa only [atLevel, Fin.val_last, move_top, Nat.sub_self, TrialSource.array, suffix]
      using h.first
  | cast j ih =>
    rw [move_coarse, level_step, level_step]
    have a := h.next j _ _ ih
    rw [move_fine] at a
    simpa only [suffix, move_fine] using a

end TrialShift

#print axioms TrialShift.level_step
#print axioms TrialShift.level_delta
#print axioms TrialShift.move_coarse
#print axioms TrialShift.move_fine
#print axioms TrialShift.along
