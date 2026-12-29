import IterRatio

/-!
# Relating the quotient to measured even-time readings

Zero denominators are removed in the nontrivial case before interpreting
any quotient as a mass.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (S : JointSpectrum H)

def JointSpectrum.evenReading (v : H) (n : ℕ) : ℝ :=
  ‖⟪v,(S.buffer ^ ((n+1)+(n+1))) v⟫_ℂ - ⟪v,S.cut 0 v⟫_ℂ‖

def JointSpectrum.readRatio (v : H) (n : ℕ) : ℝ :=
  S.evenReading v (n+1) / S.evenReading v n

theorem JointSpectrum.readRatio_eq (v : H) (n : ℕ) :
    S.readRatio v n = iterRatio (S.buffer - S.cut 0) v (n+1) ^ 2 := by
  unfold readRatio evenReading iterRatio
  rw [S.diagonal_square,S.diagonal_square,div_pow]

theorem JointSpectrum.ratio_monotone (v : H) (h : (S.buffer - S.cut 0) v ≠ 0) :
    Monotone (S.readRatio v) := by
  intro i j hij
  rw [S.readRatio_eq,S.readRatio_eq]
  apply pow_le_pow_left₀ (by unfold iterRatio; positivity)
  exact iterRatio_mono S.reduced_symm v h (Nat.succ_le_succ hij)

theorem JointSpectrum.reading_pos (v : H) (h : (S.buffer - S.cut 0) v ≠ 0)
    (n : ℕ) : 0 < S.evenReading v n := by
  rw [evenReading,S.diagonal_square]
  exact sq_pos_of_pos (iter_pos S.reduced_symm v h _)

#print axioms XuGap.JointSpectrum.evenReading
#print axioms XuGap.JointSpectrum.readRatio
#print axioms XuGap.JointSpectrum.readRatio_eq
#print axioms XuGap.JointSpectrum.ratio_monotone
#print axioms XuGap.JointSpectrum.reading_pos
end XuGap
