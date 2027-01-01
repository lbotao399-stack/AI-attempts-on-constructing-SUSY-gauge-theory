import TargetBareDifferences.Pullback

/-! A real scalar detector of the centre sign on an oriented spare bond. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

open scoped ComplexConjugate

theorem about_minus (M : Mat) (y : Point) (i : Fin 4) :
    aboutOne M (y - Pi.single i 1) = aboutOne M y - M.col i := by
  rw [eq_sub_iff_add_eq, ← BareTurned.about_step, sub_add_cancel]

theorem move_flag {M : Mat} (g : Frame M) (t : Point) (a : Axis) :
    moved g (flag t a) = flag (M *ᵥ t) (rotateAxis g a) := by
  obtain ⟨i,p⟩ := a
  have eq : (Pi.single (g.perm i) (-1) : Point) = -Pi.single (g.perm i) 1 := by
    funext j; simp [Pi.single_apply]; split <;> simp
  cases p <;> rcases g.unit i with h|h <;>
    simp [moved, flag, tip, rotateAxis, h, about_minus, BareTurned.about_step,
      move_hub, fixed_col g, eq]
  abel

def dye (w : SU2) : ℂ := (2 - (w.val 0 0 + w.val 1 1)) / 4

theorem dye_inv (w : SU2) : dye w⁻¹ = dye w := by
  simp [dye, BareTurned.inv_link, adjugate_fin_two, add_comm]

theorem dye_real (w : SU2) : conj (dye w) = dye w := by
  rw [← dye_inv w]
  have e (j : Fin 2) : conj ((w⁻¹).val j j) = w.val j j := by
    change conj (conj (w.val j j)) = _
    simp
  rw [show conj (dye w⁻¹) = dye w from by simp only [dye, map_div₀, map_sub, map_add, e, map_ofNat], dye_inv]

theorem dye_zero : dye 1 = 0 := by
  change (2 - ((1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 + (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1)) / 4 = 0
  norm_num

theorem dye_one : dye minus = 1 := by
  norm_num [dye, minus]

theorem dye_pull {M : Mat} (g : Frame M) {U V : Links} (h : PulledBack M U V)
    (t : Point) (a : Axis) :
    dye (V (flag t a)) = dye (U (flag (M *ᵥ t) (rotateAxis g a))) := by
  rw [(read_pull g _ _).mp h, move_flag]
  split <;> simp [dye_inv]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.about_minus
#print axioms TargetBareDifferences.move_flag
#print axioms TargetBareDifferences.dye
#print axioms TargetBareDifferences.dye_inv
#print axioms TargetBareDifferences.dye_real
#print axioms TargetBareDifferences.dye_zero
#print axioms TargetBareDifferences.dye_one
#print axioms TargetBareDifferences.dye_pull
