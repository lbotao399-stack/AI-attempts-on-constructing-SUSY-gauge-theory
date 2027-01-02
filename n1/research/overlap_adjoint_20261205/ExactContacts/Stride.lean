import ExactContacts.TrialCost

/-!
# Fine quaternion grids with a prescribed coarser separation
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

variable {M K : ℕ}

theorem residue_sep {i l : ℕ} (e : i < l) (h : i%M = l%M) :
    i+M ≤ l := by
  have t := Nat.le_of_dvd (Nat.sub_pos_of_lt e) ((Nat.modEq_iff_dvd' e.le).mp h)
  omega

theorem stride_gap (p : 1 ≤ R) (j : Fin 4) {i l : Fin J}
    (w : J = K*M) (h : i.val%M = l.val%M) (e : i ≠ l) :
    1/((K:ℝ)*R) ≤ ‖(trial R j i:ℂ) - trial R j l‖ := by
  have b : 0 < J := Fin.pos i
  have a : 0 < K ∧ 0 < M := ⟨Nat.pos_of_mul_pos_right (by rw [←w]; exact b : 0 < K*M),
    Nat.pos_of_mul_pos_left (by rw [←w]; exact b : 0 < K*M)⟩
  obtain ⟨k,m⟩ := a
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,trial,trial,add_sub_add_left_eq_sub,
    ←sub_div,abs_div,abs_of_pos (by positivity : 0 < (J:ℝ)*R),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have u : (M:ℝ) ≤ |(i.val:ℝ) - l.val| := by
    rcases lt_or_gt_of_ne e with d|d
    · have y := show (i.val:ℝ)+M ≤ l.val by exact_mod_cast residue_sep d h
      exact le_abs.mpr (.inr (by linarith))
    have y := show (l.val:ℝ)+M ≤ i.val by exact_mod_cast residue_sep d h.symm
    exact le_abs.mpr (.inl (by linarith))
  exact le_trans (show 1*((J:ℝ)*R) ≤ M*((K:ℝ)*R) by rw [w];push_cast;exact le_of_eq (by ring))
    (mul_le_mul_of_nonneg_right u (by positivity))

end ExactContacts.Fluctuation
