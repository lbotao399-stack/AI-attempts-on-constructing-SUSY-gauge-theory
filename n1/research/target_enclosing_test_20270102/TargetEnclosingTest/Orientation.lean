import TargetEnclosingTest.Partials

/-! Fix the oriented volume tensor by a determinant. Two swaps are needed for the two derivatives of the axial test. -/

namespace TargetEnclosingTest
noncomputable section
open GoT Filter Topology
open scoped SchwartzMap LineDeriv ContDiff
local notation "I4" => Fin 4
local notation "Tst" => GoT.Test
def levi (i j k l : I4) : ℂ :=
  Matrix.detRowAlternating (R := ℂ) (n := I4)
    ![Pi.single i 1,Pi.single j 1,Pi.single k 1,Pi.single l 1]

theorem orientation : levi 0 1 2 3 = 1 := by
  let A : Matrix I4 I4 ℂ :=
    Matrix.of ![Pi.single 0 1,Pi.single 1 1,Pi.single 2 1,Pi.single 3 1]
  have eq : A = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  change A.det = 1
  rw [eq,Matrix.det_one]

theorem swap_first (i j k l : I4) : levi k j i l = -levi i j k l := by
  let v : I4 → I4 → ℂ := ![Pi.single i 1,Pi.single j 1,Pi.single k 1,Pi.single l 1]
  have e : v ∘ Equiv.swap (0:I4) 2 =
      ![Pi.single k 1,Pi.single j 1,Pi.single i 1,Pi.single l 1] := by
    funext t
    fin_cases t <;> rfl
  unfold levi
  rw [← e]
  exact Matrix.detRowAlternating.map_swap v (by decide : (0:I4) ≠ 2)

theorem swap_middle (i j k l : I4) : levi i k j l = -levi i j k l := by
  let v : I4 → I4 → ℂ := ![Pi.single i 1,Pi.single j 1,Pi.single k 1,Pi.single l 1]
  have e : v ∘ Equiv.swap (1:I4) 2 =
      ![Pi.single i 1,Pi.single k 1,Pi.single j 1,Pi.single l 1] := by
    funext t
    fin_cases t <;> rfl
  unfold levi
  rw [← e]
  exact Matrix.detRowAlternating.map_swap v (by decide : (1:I4) ≠ 2)

end
end TargetEnclosingTest

#print axioms TargetEnclosingTest.levi
#print axioms TargetEnclosingTest.orientation
#print axioms TargetEnclosingTest.swap_first
#print axioms TargetEnclosingTest.swap_middle
