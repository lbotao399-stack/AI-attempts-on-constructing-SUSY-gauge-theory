import XuGap.ActualNativeRepairProjectedPadding948

/-! Exact native sup-ball intersection, including period wrapping.
A true short lifted displacement splits into two bounded signed boxes;
this is the physical geometry of original marked-component route
supports, not an independent random-field assertion. -/
noncomputable section
namespace XuGap.ActualNativeRepairBallIntersection948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
variable {n:ℕ}

def clippedOffset (b:ℕ)(r:Index):Index := fun i=>max (-(b:ℤ)) (min (b:ℤ) (r i))

theorem clipped_offset_bounds (b d:ℕ)(r:Index)(hr:∀ i,|r i|≤(b:ℤ)+d):
    (∀ i,|clippedOffset b r i|≤(b:ℤ)) ∧
    (∀ i,|(clippedOffset b r-r) i|≤(d:ℤ)):=by
  have bound (i:Fin 4): |clippedOffset b r i|≤(b:ℤ) ∧
      |clippedOffset b r i-r i|≤(d:ℤ):=by
    have hh:=abs_le.mp (hr i)
    by_cases hlo:r i < -(b:ℤ)
    · have hle:r i≤(b:ℤ):=by omega
      rw [clippedOffset,min_eq_right hle,max_eq_left (le_of_lt hlo)]
      exact ⟨abs_le.mpr (by omega),abs_le.mpr (by omega)⟩
    · by_cases hhi:(b:ℤ)<r i
      · rw [clippedOffset,min_eq_left (le_of_lt hhi),max_eq_right (by omega)]
        exact ⟨abs_le.mpr (by omega),abs_le.mpr (by omega)⟩
      · rw [clippedOffset,min_eq_right (le_of_not_gt hhi),max_eq_right (le_of_not_gt hlo)]
        exact ⟨abs_le.mpr (by omega),abs_le.mpr (by omega)⟩
  exact ⟨fun i=>(bound i).1,fun i=>(bound i).2⟩

theorem actual_balls_meet_of_lift (b d:ℕ)(x y:Site n)(r:Index)
    (hr:torusShift n x r=y)(hb:∀ i,|r i|≤(b:ℤ)+d):
    ∃ z:Site n,z∈actualSiteBall b x ∧ z∈actualSiteBall d y:=by
  let s:=clippedOffset b r
  have hs:=clipped_offset_bounds b d r hb
  refine ⟨torusShift n x s,actual_ball_of_lift b x s hs.1,?_⟩
  have he:torusShift n y (s-r)=torusShift n x s:=by
    have ha:r+(s-r)=s:=by abel
    rw [←hr,torusShift_add,ha]
  rw [←he]
  exact actual_ball_of_lift d y (s-r) hs.2

theorem actual_box_ball_intersection_iff (b d:ℕ)(x y:Site n):
    (∃ z:Site n,z∈actualSiteBall b x ∧ z∈actualSiteBall d y) ↔
      ∃ r:Index,torusShift n x r=y ∧ ∀ i,|r i|≤(b:ℤ)+d:=by
  constructor
  · rintro ⟨z,hx,hy⟩
    exact actual_ball_overlap_lift b d x y z hx hy
  · rintro ⟨r,hr,hb⟩
    exact actual_balls_meet_of_lift b d x y r hr hb

end XuGap.ActualNativeRepairBallIntersection948
end
#print axioms XuGap.ActualNativeRepairBallIntersection948.clipped_offset_bounds
#print axioms XuGap.ActualNativeRepairBallIntersection948.actual_balls_meet_of_lift
#print axioms XuGap.ActualNativeRepairBallIntersection948.actual_box_ball_intersection_iff
