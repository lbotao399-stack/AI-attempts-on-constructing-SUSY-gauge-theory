import TrialShift.Record

/-! Use the same input vector on the common fine suffix. Only one pair of reset walks is compared. -/

noncomputable section

open Set Metric
open XuGap.ActualU03FixedTrajectory948 XuGap.ActualU03FitBounds948
open XuGap.ActualU03TrajectoryPacket948 XuGap.ActualU03UniformFit948
open XuGap.ActualStationaryTrialHistory948

namespace TrialShift

variable {n : ℕ} {E : Type*}

variable {K : ℕ} {G : Type*}

def move (K : ℕ) (s : Fin (n+1)) : Fin (n+K+1) := ⟨K + s.val, by omega⟩

def suffix (K : ℕ) (w : Trial (n+K)) : Trial n := fun s => w (move K s)

theorem move_top (n K : ℕ) : move K (Fin.last n) = Fin.last (n+K) := by
  apply Fin.ext
  simp [move, add_comm]

theorem suffix_end (K : ℕ) (w : Trial (n+K)) : top (suffix K w) = top w := by
  simp only [top, suffix, move_top]

/-- This sign agrees with the forward sum (4) from the coarse end. -/
def gain (P : OriginalFit n) (T : TrialSource n E) (v : Trial n) (j : ℕ) : ℂ :=
  T.delta v j - P.m j

theorem push_sum (P : OriginalFit n) (T : TrialSource n E) (v : Trial n)
    (u : ℝ) (s : Fin (n+1)) :
    push P T u v s = P.x + u + ∑ j ∈ Finset.range s.val, gain P T v j := by
  simp only [push, phi, OriginalFit.c, centers, gain, Finset.sum_sub_distrib]
  ring

def early (Q : OriginalFit n) (U : TrialSource n G)
    (w : Trial n) (K' : ℕ) : ℂ :=
  ∑ j ∈ Finset.range K', gain Q U w j

def mismatch (K : ℕ) (P : OriginalFit n) (T : TrialSource n E)
    (Q : OriginalFit (n+K)) (U : TrialSource (n+K) G)
    (w : Trial (n+K)) (s : Fin (n+1)) : ℂ :=
  ∑ j ∈ Finset.range s.val, (gain P T (suffix K w) j - gain Q U w (K+j))

theorem compare_walks (K : ℕ) (P : OriginalFit n) (T : TrialSource n E)
    (Q : OriginalFit (n+K)) (U : TrialSource (n+K) G)
    (w : Trial (n+K)) (s : Fin (n+1)) (l h C : ℝ) :
    push P T (target l h C) (suffix K w) s - push Q U (mid l h) w (move K s) =
      P.x - Q.x + (C:ℂ)/2 - early Q U w K + mismatch K P T Q U w s := by
  rw [push_sum, push_sum]
  simp only [move, target, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat,
    Finset.sum_range_add, early, mismatch, Finset.sum_sub_distrib]
  ring

end TrialShift

#print axioms TrialShift.move_top
#print axioms TrialShift.suffix_end
#print axioms TrialShift.push_sum
#print axioms TrialShift.compare_walks
