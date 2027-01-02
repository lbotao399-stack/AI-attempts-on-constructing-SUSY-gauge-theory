import PhysicalWindows.Volume

/-! Physical link midpoints are exact sites of the torus of twice the period. The half-lattice step depends on the direction of each link. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)
variable {n : ℕ} [NeZero n]


def axis (i k : Fin 4) : ℤ := if k = i then 1 else 0

def doubled (i : Coordinate n) : Site (2*n) :=
  fun k => ((2:ℤ)*(anchor i.1.1 k).val + axis i.1.2 k : ℤ)

omit [NeZero n] in
theorem axis_change (i j k : Fin 4) : |axis i k - axis j k| ≤ 1 := by
  unfold axis
  split_ifs <;> norm_num

theorem midpoint_shift (i j : Coordinate n) (r : Index)
    (e : torusShift (anchor i.1.1) r = anchor j.1.1) :
    torusShift (doubled i) (fun k => 2*r k + (axis j.1.2 k-axis i.1.2 k)) = doubled j := by
  funext k
  have h : (((anchor i.1.1 k).val + r k : ℤ) : ZMod n) =
      (((anchor j.1.1 k).val : ℤ) : ZMod n) := by
    simpa [torusShift] using congrFun e k
  have l := times_width h 2
  simp only [torusShift,doubled,← Int.cast_add]
  rw [show (2:ℤ)*(anchor i.1.1 k).val+axis i.1.2 k+(2*r k+(axis j.1.2 k-axis i.1.2 k)) =
        2*((anchor i.1.1 k).val+r k)+axis j.1.2 k by ring]
  rw [Int.cast_add,Int.cast_add]
  norm_num only [Nat.cast_ofNat] at l
  exact congrArg (· + (axis j.1.2 k : ZMod (2*n))) l

theorem midpoint_distance (i j : Coordinate n) :
    nativeSupDist (doubled i) (doubled j) ≤
      2*nativeSupDist (anchor i.1.1) (anchor j.1.1)+1 := by
  obtain ⟨r,e,h⟩ := nativeSupSpec (anchor i.1.1) (anchor j.1.1)
  apply distance_le (midpoint_shift i j r e)
  intro k
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (show (0:ℤ) ≤ 2 by norm_num)]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left (h k) (by norm_num)) (axis_change _ _ _)

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.axis
#print axioms XuGap.PhysicalWindows.doubled
#print axioms XuGap.PhysicalWindows.axis_change
#print axioms XuGap.PhysicalWindows.midpoint_shift
#print axioms XuGap.PhysicalWindows.midpoint_distance
