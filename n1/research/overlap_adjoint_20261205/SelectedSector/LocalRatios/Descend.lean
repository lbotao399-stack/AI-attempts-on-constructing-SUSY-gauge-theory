import RatioSupport.Actual

/-! Reverse the doubled-midpoint projection on a wrapped four-torus. A difference of link directions costs at most one unit on the doubled torus. -/
namespace XuGap.LocalRatios
noncomputable section
open scoped BigOperators

open OccupiedCover ActualNativeFaceSelectorBall851 ActualStoredFaceSelectorPrice851
open PhysicalWindows (Coordinate cell midpoint axis doubled roster)
variable {n l m r : ℕ} [NeZero n] [NeZero l] [NeZero m]

theorem descend (i j : Coordinate n) (d : Index) (e : torusShift (doubled i) d = doubled j)
    (k : Fin 4) : ∃ w : ℤ,
      anchor i.1.1 k + (w : ZMod n) = anchor j.1.1 k ∧ |2*w| ≤ |d k|+1 := by
  let x := anchor i.1.1 k
  let y := anchor j.1.1 k
  have h : (((2:ℤ)*x.val + axis i.1.2 k + d k : ℤ) : ZMod (2*n)) =
      (((2:ℤ)*y.val + axis j.1.2 k : ℤ) : ZMod (2*n)) := by
    simpa only [x,y,torusShift,doubled,Int.cast_add] using congrFun e k
  obtain ⟨t,z⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  push_cast at z
  refine ⟨(y.val:ℤ) - x.val - n*t,?_,?_⟩
  · change x + _ = y
    simp
  rw [show 2*((y.val:ℤ) - x.val - n*t) = d k + (axis i.1.2 k - axis j.1.2 k)
    by linarith only [z]]
  exact (abs_add_le _ _).trans (add_le_add le_rfl (PhysicalWindows.axis_change _ _ _))

theorem descending (i j : Coordinate n) (hs : 0 < r)
    (b : nativeSupDist (doubled i) (doubled j) ≤ r) :
    nativeSupDist (anchor i.1.1) (anchor j.1.1) ≤ r := by
  obtain ⟨d,e,h⟩ := nativeSupSpec (doubled i) (doubled j)
  choose w hw q using descend i j d e
  refine distance_le (r:=w) (funext hw) ?_
  intro k
  have c := q k
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℤ) < 2)] at c
  have a := h k
  omega

theorem patch (o : Index) {i j : Coordinate (l*m)} (hr : 0 < r)
    {h : 0 ≤ (r:ℝ)} (hj : j ∈ (roster l m r h).patch i) :
    nativeSupDist (cell l m o i) (cell l m o j) ≤ r := by
  have a := (PhysicalWindows.membership _ _ h).mp hj
  have hl := Nat.pos_of_ne_zero (NeZero.ne l)
  rw [PhysicalWindows.midpoint,div_le_iff₀ (by positivity)] at a
  apply parent_distance o
  apply descending i j (Nat.mul_pos hr hl)
  have b : (nativeSupDist (doubled i) (doubled j):ℝ) ≤ (r:ℝ)*l := by
    linarith only [a,show (0:ℝ) ≤ r*(l:ℝ) by positivity]
  exact_mod_cast b

end
end XuGap.LocalRatios
#print axioms XuGap.LocalRatios.descend
#print axioms XuGap.LocalRatios.descending
#print axioms XuGap.LocalRatios.patch
