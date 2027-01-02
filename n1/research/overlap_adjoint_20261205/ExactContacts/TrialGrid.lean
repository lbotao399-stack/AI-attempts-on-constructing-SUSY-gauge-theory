import LatticeGap.Fields
import XuGap.ActualU1GaugeContinuityU01

/-!
# The finite grid of small quaternion perturbations
-/

noncomputable section
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
open MeasureTheory Filter Topology
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1GaugeContinuityU01
open LatticeGap
namespace ExactContacts.Fluctuation

variable {n : ℕ} [NeZero n] {d k J : ℕ} {a β R : ℝ}

def trial (R : ℝ) (j : Fin 4) (i : Fin J) : ℝ :=
  (if j = 0 then 1 else 0) + (i.val:ℝ)/(J*R)

theorem trial_range (p : 1 ≤ R) (j : Fin 4) (i : Fin J) :
    (if j = 0 then (1:ℝ) else 0) ≤ trial R j i ∧
    trial R j i ≤ (if j = 0 then (1:ℝ) else 0) + 1/R := by
  have k := i.isLt
  have b : 0 < J := by omega
  unfold trial
  refine ⟨le_add_of_nonneg_right (by positivity), add_le_add_left ?_ _⟩
  rw [←div_div,div_le_div_iff_of_pos_right (by positivity),
    div_le_one (by positivity)]
  exact_mod_cast k.le

theorem trial_abs (p : 1 ≤ R) (j : Fin 4) (i : Fin J) :
    |trial R j i| ≤ 2 := by
  obtain ⟨h,t⟩ := trial_range p j i
  have v : 1/R ≤ 1 := (div_le_one (by positivity)).mpr p
  apply abs_le.mpr
  split_ifs at * <;> constructor <;> linarith

theorem trial_gap (p : 1 ≤ R) (j : Fin 4) {i l : Fin J} (e : i ≠ l) :
    1/((J:ℝ)*R) ≤ ‖(trial R j i:ℂ) - trial R j l‖ := by
  have m : 0 < J := Fin.pos i
  rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,trial,trial,
    add_sub_add_left_eq_sub,←sub_div,abs_div,abs_of_pos (by positivity : 0 < (J:ℝ)*R),
    div_le_div_iff_of_pos_right (by positivity)]
  rcases lt_or_gt_of_ne e with x|x
  · have a : ((i.val:ℝ)+1) ≤ l.val := by exact_mod_cast (show i.val+1 ≤ l.val from x)
    exact le_abs.mpr (.inr (by linarith))
  have a : ((l.val:ℝ)+1) ≤ i.val := by exact_mod_cast (show l.val+1 ≤ i.val from x)
  exact le_abs.mpr (.inl (by linarith))

theorem trial_inj (p : 1 ≤ R) (j : Fin 4) :
    Function.Injective (fun i : Fin J => (trial R j i : ℂ)) := by
  intro i l h
  by_contra e
  have m : 0 < J := Fin.pos i
  have w := trial_gap p j e
  dsimp only at h
  rw [h,sub_self,norm_zero] at w
  exact (not_lt_of_ge w) (by positivity)

end ExactContacts.Fluctuation
