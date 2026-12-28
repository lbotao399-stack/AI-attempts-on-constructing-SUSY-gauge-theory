import TwistSlope

/-!
# Vacuum words at the same site weight
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

open Finset
open XuGap.ActualFiniteSU2OverlapU01 (Config Site coord advance SU2 fundamental colorBasis Slot)
open XuGap.MagneticSpin947 (Spin)
open XuGap.NativeFourierGradient947 (coordinateStep)
open XuGap.ActualMagneticSignedPaths (opposite)
variable {n : ℕ} [NeZero n]
open Matrix Module Submodule
variable {U : Config n} {D B C W r : ℝ} {d : Band U B}
variable {m : ℕ} {Z : Reading d m}

def vacuumRadius (d : Band U B) (D : ℝ) := letterCost d.A (2*pointCost D)

theorem vacuumRadius_pos (r : FlatControl d D) : 0 ≤ vacuumRadius d D :=
  zero_le_one.trans (letterCost_one d.ha (mul_nonneg (by norm_num) (pointCost_pos r.positive).le))

theorem vacuum_cost (r : FlatControl d D) (T : BandSlope d) :
    costs T 0 (vacuumRadius d D) := by
  refine ⟨le_rfl,vacuumRadius_pos r,?_,?_⟩
  · rintro ⟨_|_,v⟩ f
    · exact (erase_norm _ _).trans
        (mul_le_mul_of_nonneg_right (flat_removal r T v) (norm_nonneg _))
    · exact (insert_norm _ _).trans
        (mul_le_mul_of_nonneg_right (flat_birth r T v) (norm_nonneg _))
  · intro u hu nu
    rw [(flat_no_kernel r.floor).2,Submodule.mem_bot] at hu
    simp [hu] at nu

theorem vacuum_word (r : FlatControl d D) (o : Ordered Z) (w : List (Source n)) :
    ‖markedEntry Z [] w‖ ≤ Z.D.det.re * ((vacuumRadius d D)^w.length*wordSize w) := by
  obtain ⟨T⟩ := slope_exists (flat_inj r.floor)
  have y := marked_factor o T [] (by simp) w
  rw [←strip_inner] at y
  rw [y,norm_mul,reading_sign Z o,Complex.ofReal_re,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  by_cases e : Z.D.det = 0
  · simp [e]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  simpa using stripped_amplitude T _ (right_filled o) (right_clear e)
    (vacuum_cost r T) [] (by simp [allowed]) w

theorem vacuum_sum (r : FlatControl d D) (o : Ordered Z) (P : WordSum n) :
    ‖wordRead Z [] P‖ ≤ Z.D.det.re * wordCost (vacuumRadius d D) P := by
  induction P with
  | nil => simp [wordRead,wordCost]
  | cons z P ih =>
    change ‖z.1 * markedEntry Z [] z.2 + wordRead Z [] P‖ ≤
      _ * (wordWeight (vacuumRadius d D) z + wordCost (vacuumRadius d D) P)
    rw [mul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    rw [norm_mul]
    refine (mul_le_mul_of_nonneg_left (vacuum_word r o z.2) (norm_nonneg _)).trans_eq ?_
    unfold wordWeight
    ring

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.vacuumRadius_pos
#print axioms XuGap.MagneticGrid.vacuum_cost
#print axioms XuGap.MagneticGrid.vacuum_word
#print axioms XuGap.MagneticGrid.vacuum_sum
