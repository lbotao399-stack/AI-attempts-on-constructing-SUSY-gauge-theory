import PhysicalWindows.Lift

/-! Construct each physical window by the true torus midpoint test in coarse units. Its membership includes all three real colors and the equality case. -/
namespace XuGap.PhysicalWindows
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open WindowJets ActualPhysicalWindowResidual851
variable {l m : ℕ} [NeZero l] [NeZero m] (o : Index)

def midpoint (l m : ℕ) [NeZero l] [NeZero m] (i j : Coordinate (l*m)) :=
  (nativeSupDist (doubled i) (doubled j) : ℝ)/(2*l)

def roster (l m : ℕ) [NeZero l] [NeZero m] (r : ℝ) (hr : 0 ≤ r) :
    NativeWindowRoster (Coordinate (l*m)) where
  patch i := Finset.univ.filter (fun j => midpoint l m i j ≤ r/20)
  center i := by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,midpoint,distance_self,Nat.cast_zero,
      zero_div]
    positivity

theorem membership (i j : Coordinate (l*m)) {r : ℝ} (hr : 0 ≤ r) :
    j ∈ (roster l m r hr).patch i ↔ midpoint l m i j ≤ r/20 := by
  simp only [roster,Finset.mem_filter,Finset.mem_univ,true_and]

theorem color (i : Coordinate (l*m)) (j : ActualFiniteSU2OverlapU01.Link (l*m))
    (a b : Fin 3) {r : ℝ} (hr : 0 ≤ r) :
    (j,a) ∈ (roster l m r hr).patch i ↔ (j,b) ∈ (roster l m r hr).patch i := by
  rw [membership,membership]
  rfl

theorem projection_bound (i j : Coordinate (l*m)) :
    midpoint l m i j < distance l m o i j + 1 := by
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have h := fiber_distance o (anchor i.1.1) (anchor j.1.1)
  have q : nativeSupDist (doubled i) (doubled j) <
      2*l*(nativeSupDist (cell l m o i) (cell l m o j)+1) := by
    rw [Nat.mul_add,Nat.mul_one,mul_assoc]
    unfold cell
    have k := midpoint_distance i j
    omega
  rw [midpoint,div_lt_iff₀ (by positivity),mul_comm _ (2*(l:ℝ)),distance]
  exact_mod_cast q

end
end XuGap.PhysicalWindows
#print axioms XuGap.PhysicalWindows.midpoint
#print axioms XuGap.PhysicalWindows.roster
#print axioms XuGap.PhysicalWindows.membership
#print axioms XuGap.PhysicalWindows.color
#print axioms XuGap.PhysicalWindows.projection_bound
