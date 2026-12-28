import XuGap.CutMultiplier

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Isolate a marked line beside an arbitrary ordered source word

Both marked arguments are placed at the front. Index i starts at
zero in the spectator list. The minus from the second position is
moved to the other side before the triangle inequality.
-/

variable {n : ℕ} [NeZero n] {U : Config n} {β s : ℝ}

def sourceWordAt (U : Config n) (l : List (Test (Slot n))) := centeredSource U (letters l)

theorem height_isolate (ha : gaugeDensity β U ≠ 0) (hs : 0 < s)
    (x y : Test (Slot n)) (l : List (Test (Slot n))) :
    lineAt U s x y * sourceWordAt U l = sourceWordAt U ((x ᵥ* atom U s) :: y :: l) +
      ∑ i : Fin l.length, (-1:ℂ)^i.val * lineAt U s x (l.get i) *
        sourceWordAt U (y :: l.eraseIdx i.val) := by
  have a := (delete_atom ha hs.ne' x).prepend (gen y * letters l)
  rw [leftErase_step,leftErase_sum,map_sub,map_smul,smul_eq_mul,Finset.mul_sum,map_sum] at a
  simp only [Algebra.mul_smul_comm,map_smul,smul_eq_mul] at a
  simp only [sourceWordAt,letters_cons,lineAt]
  exact (sub_eq_iff_eq_add.mp a.symm)

theorem height_inequality (ha : gaugeDensity β U ≠ 0) (hs : 0 < s)
    (w : ℂ) (x y : Test (Slot n)) (l : List (Test (Slot n))) :
    ‖w * lineAt U s x y‖ * ‖sourceWordAt U l‖ ≤ ‖w * sourceWordAt U ((x ᵥ* atom U s) :: y :: l)‖ +
      ∑ i : Fin l.length, ‖w * lineAt U s x (l.get i)‖ * ‖sourceWordAt U (y :: l.eraseIdx i.val)‖ := by
  rw [← norm_mul,mul_assoc,height_isolate ha hs,mul_add,mul_sum]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  refine (norm_sum_le _ _).trans (sum_le_sum ?_)
  intro i _
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,mul_assoc]
  exact le_rfl

#print axioms XuGap.OriginalMeasure.Occupied.height_isolate
#print axioms XuGap.OriginalMeasure.Occupied.height_inequality

end XuGap.OriginalMeasure.Occupied
