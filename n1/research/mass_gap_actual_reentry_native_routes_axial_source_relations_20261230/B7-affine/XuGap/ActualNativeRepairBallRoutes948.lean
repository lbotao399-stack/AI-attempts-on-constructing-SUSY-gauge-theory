import XuGap.ActualNativeRepairBallIntersection948
import Mathlib.Logic.Relation

/-! Genuine native nearest-neighbour routes in the original sup ball.
No assumption of a globally injective chart is needed for route existence. -/
namespace XuGap.ActualNativeRepairBallRoutes948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairBallIntersection948
variable {n:ℕ}
noncomputable section

def axisOffset (i:Fin 4)(s:ℤ):Index:=fun j=>if j=i then s else 0

def nativeStepIn (S:Finset (Site n))(x y:Site n):Prop:=
  x∈S ∧ y∈S ∧ ∃ i:Fin 4,∃ s:ℤ,(s=1∨s= -1) ∧ torusShift n x (axisOffset i s)=y

def toward (a:ℤ):ℤ:=if 0<a then 1 else -1

theorem toward_sign (a:ℤ):toward a=1∨toward a= -1:=by unfold toward; split <;> simp

theorem toward_decreases (a:ℤ)(ha:a≠0):
    (a-toward a).natAbs<a.natAbs:=by
  unfold toward
  split <;> omega

theorem toward_stays (a:ℤ)(ha:a≠0)(b:ℕ)(hb:|a|≤(b:ℤ)):
    |a-toward a|≤(b:ℤ):=by
  have hh:=abs_le.mp hb
  apply abs_le.mpr
  unfold toward
  split <;> omega

theorem actual_ball_route_of_lift (b:ℕ)(x:Site n)(r:Index)(hb:∀ i,|r i|≤(b:ℤ)):
    Relation.ReflTransGen (nativeStepIn (actualSiteBall b x)) x (torusShift n x r):=by
  classical
  by_cases hr:r=0
  · rw [hr,torusShift_zero]
  · have hex:∃ i:Fin 4,r i≠0:=by
      apply Classical.byContradiction
      intro hn
      apply hr
      funext j
      exact not_ne_iff.mp (fun hj=>hn ⟨j,hj⟩)
    obtain ⟨i,hi⟩:=hex
    let u:=axisOffset i (toward (r i))
    let w:=r-u
    have hwj (j:Fin 4):w j=r j-if j=i then toward (r i) else 0:=rfl
    have hw:∀ j,|w j|≤(b:ℤ):=by
      intro j
      rw [hwj]
      by_cases hj:j=i
      · subst j; simpa using toward_stays (r i) hi b (hb i)
      · simpa [hj] using hb j
    have hlen:indexNatLength w < indexNatLength r:=by
      unfold indexNatLength
      apply Finset.sum_lt_sum
      · intro j _
        rw [hwj]
        by_cases hj:j=i
        · subst j; simpa using (le_of_lt (toward_decreases (r i) hi))
        · simp [hj]
      · refine ⟨i,Finset.mem_univ _,?_⟩
        rw [hwj,if_pos rfl]
        exact toward_decreases (r i) hi
    have hh:=actual_ball_route_of_lift b x w hw
    apply hh.tail
    refine ⟨actual_ball_of_lift b x w hw,actual_ball_of_lift b x r hb,i,toward (r i),toward_sign _,?_⟩
    have hsum:w+u=r:=by dsimp [w]; abel
    change torusShift n (torusShift n x w) u=torusShift n x r
    rw [torusShift_add,hsum]
termination_by indexNatLength r
decreasing_by exact hlen

theorem native_step_symmetric (S:Finset (Site n)):Symmetric (nativeStepIn S):=by
  intro x y h
  obtain ⟨hx,hy,i,s,hs,h⟩:=h
  refine ⟨hy,hx,i,-s,?_,?_⟩
  · rcases hs with h|h <;> simp [h]
  · have ha:axisOffset i (-s)= -axisOffset i s:=by
      funext j
      by_cases hj:j=i <;> simp [axisOffset,hj]
    rw [ha,←h,torusShift_add,add_neg_cancel,torusShift_zero]

theorem actual_ball_route (b:ℕ)(x y z:Site n)
    (hy:y∈actualSiteBall b x)(hz:z∈actualSiteBall b x):
    Relation.ReflTransGen (nativeStepIn (actualSiteBall b x)) y z:=by
  obtain ⟨r,hr,hbr⟩:=actual_lift_of_ball b x y hy
  obtain ⟨s,hs,hbs⟩:=actual_lift_of_ball b x z hz
  have h1:=actual_ball_route_of_lift b x r hbr
  have h2:=actual_ball_route_of_lift b x s hbs
  rw [hr] at h1
  rw [hs] at h2
  exact (Relation.ReflTransGen.symmetric (native_step_symmetric _) h1).trans h2

end
end XuGap.ActualNativeRepairBallRoutes948

#print axioms XuGap.ActualNativeRepairBallRoutes948.actual_ball_route_of_lift
#print axioms XuGap.ActualNativeRepairBallRoutes948.native_step_symmetric
#print axioms XuGap.ActualNativeRepairBallRoutes948.actual_ball_route
