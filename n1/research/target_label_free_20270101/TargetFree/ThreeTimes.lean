import TargetFree.Ray

/-! Three time translates on either side. The two scalar Hankel determinants are rational and nonzero. -/

namespace TargetFree
open Matrix
noncomputable section

open Paper

abbrev GroupIndex := Fin 3
abbrev Panel := GroupIndex × Labels

theorem panel_count : Fintype.card Panel = 90 := by
  simp [Panel,GroupIndex,counts.2.2]

def front (i : GroupIndex) : Space := EuclideanSpace.single 3 ((i.val : ℝ) + 1)
def back (j : GroupIndex) : Space := EuclideanSpace.single 3 (-(j.val : ℝ))
def axisTime : Axis → ℝ := Pi.single 3 1
def lag (i j : GroupIndex) : ℝ := (i.val : ℝ) + 1 + j.val

theorem time_ne : axisTime ≠ 0 := Function.ne_iff.mpr ⟨3,by simp [axisTime]⟩
theorem lag_pos (i j : GroupIndex) : 0 < lag i j := by unfold lag; positivity

theorem ordered_times (i j : GroupIndex) : back j 3 < front i 3 := by
  simp [back,front]
  linarith [show 0 ≤ (j.val : ℝ) by positivity,show 0 ≤ (i.val : ℝ) by positivity]

theorem time_displacement (i j : GroupIndex) :
    displacement (front i,back j) = lag i j • axisTime := by
  funext r
  by_cases h : r = 3
  · subst r
    simp [front,back,axisTime,lag,displacement,sub_eq_add_neg]
  · simp [front,back,axisTime,lag,displacement,h]

def moments (p : ℕ) : Matrix GroupIndex GroupIndex ℂ :=
  Matrix.of fun i j => (lag i j : ℂ)⁻¹ ^ p

set_option maxHeartbeats 400000 in
theorem two_determinants : (moments 6).det ≠ 0 ∧ (moments 7).det ≠ 0 := by
  norm_num [Matrix.det_fin_three,moments,lag,GroupIndex,Fin.val_ofNat]

end
end TargetFree

#print axioms TargetFree.GroupIndex
#print axioms TargetFree.Panel
#print axioms TargetFree.panel_count
#print axioms TargetFree.front
#print axioms TargetFree.back
#print axioms TargetFree.axisTime
#print axioms TargetFree.lag
#print axioms TargetFree.time_ne
#print axioms TargetFree.lag_pos
#print axioms TargetFree.ordered_times
#print axioms TargetFree.time_displacement
#print axioms TargetFree.moments
#print axioms TargetFree.two_determinants
