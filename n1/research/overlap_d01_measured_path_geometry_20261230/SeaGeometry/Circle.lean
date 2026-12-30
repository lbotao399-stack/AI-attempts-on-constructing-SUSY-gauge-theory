import SeaRoots.Application

/-! The circular distance on the actual site coordinates, including small periods and antipodal ties. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaGeometry

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
variable {n : ℕ}

def delta (i j : Fin n) : ℕ := j.val - i.val + (i.val - j.val)

def arc (i j : Fin n) : ℕ := min (delta i j) (n - delta i j)

theorem arc_refl (i : Fin n) : arc i i = 0 := by simp [arc,delta]

theorem arc_flip (i j : Fin n) : arc i j = arc j i := by
  simp only [arc,delta,add_comm]

theorem arc_triangle (i j k : Fin n) : arc i k ≤ arc i j + arc j k := by
  unfold arc delta
  omega

variable [NeZero n]

theorem arc_shift (i : Fin n) (k : ℕ) (hk : k ≤ n) :
    arc i (i + (k : Fin n)) = min k (n-k) := by
  have he : (i + (k : Fin n)).val = (i.val + k) % n := by
    rw [Fin.val_add,Fin.val_natCast,Nat.add_mod_mod]
  by_cases h : i.val + k < n
  · rw [Nat.mod_eq_of_lt h] at he
    unfold arc delta
    omega
  · rw [Nat.mod_eq_sub_mod (le_of_not_gt h),Nat.mod_eq_of_lt (by omega)] at he
    unfold arc delta
    omega

theorem arc_one (i : Fin n) : arc i (i+1) ≤ 1 := by
  simpa using (arc_shift i 1 (NeZero.pos n)).le.trans (min_le_left _ _)

#print axioms XuGap.SeaGeometry.delta
#print axioms XuGap.SeaGeometry.arc
#print axioms XuGap.SeaGeometry.arc_refl
#print axioms XuGap.SeaGeometry.arc_flip
#print axioms XuGap.SeaGeometry.arc_triangle
#print axioms XuGap.SeaGeometry.arc_shift
#print axioms XuGap.SeaGeometry.arc_one

end XuGap.SeaGeometry
