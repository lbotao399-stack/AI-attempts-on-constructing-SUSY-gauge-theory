import XuGap.ActualStationaryAntiperiodicArithmetic948
import XuGap.ActualStationaryAntiperiodicLift948

/-! Actual short connected support lift: choose one original rooted
tree path to every retained label. Every extra edge has its own true
displacement with a short cycle bound. Its equality on the lift is
derived, not assumed, so all repeated labels have the same phase.
This is local geometry, no global AP/periodic equivalence. -/
noncomputable section
namespace XuGap.ActualStationaryFixedPeriodShortChart948
open XuGap.ActualNativeHaarWeights XuGap.ActualNativeTorusWeight
open XuGap.ActualStationaryAPSpinCocycle948
open XuGap.ActualStationaryAntiperiodicArithmetic948 XuGap.ActualStationaryAntiperiodicLift948
variable {n:ℕ} [NeZero n]

omit [NeZero n] in
theorem short_lift_unique (x:Site n) (r s:Index)
    (h:torusShift n x r=torusShift n x s) (hshort:indexLength r+indexLength s < (n:ℝ)):
    r=s:=by
  by_contra hn
  have he(i:Fin 4):(r i:ZMod n)=(s i:ZMod n):=add_left_cancel (congrFun h i)
  have hm:=mismatch_length n r s he hn
  have hcast:(n:ℝ)≤(indexNatLength r:ℝ)+(indexNatLength s:ℝ):=by exact_mod_cast hm
  rw [indexNatLength_cast,indexNatLength_cast] at hcast
  exact (not_le_of_gt hshort) hcast

variable {I:Type*}
structure RootedShortChart (root:Site n) (v:I → Site n) (D:ℝ) where
  p : I → Index
  endpoint : ∀i,torusShift n root (p i)=v i
  radius : ∀i,indexLength (p i)≤D

omit [NeZero n] in
theorem RootedShortChart.same_vertex {root:Site n} {v:I → Site n} {D:ℝ}
    (T:RootedShortChart root v D) (hshort:2*D < (n:ℝ)) (i j:I) (h:v i=v j):
    T.p i=T.p j:=by
  apply short_lift_unique root _ _ (by rw [T.endpoint,T.endpoint,h])
  linarith [T.radius i,T.radius j]

omit [NeZero n] in
theorem RootedShortChart.edge_lift {root:Site n} {v:I → Site n} {D E:ℝ}
    (T:RootedShortChart root v D) (hshort:2*D+E < (n:ℝ))
    (i j:I) (r:Index) (h:torusShift n (v i) r=v j) (he:indexLength r≤E):
    T.p i+r=T.p j:=by
  apply short_lift_unique root _ _ (by rw [←torusShift_add,T.endpoint,h,T.endpoint])
  linarith [indexLength_add_le (T.p i) r,T.radius i,T.radius j]

theorem RootedShortChart.edge_phase {root:Site n} {v:I → Site n} {D E:ℝ}
    (T:RootedShortChart root v D) (hshort:2*D+E < (n:ℝ))
    (ap:Fin 4 → Bool) (i j:I) (r:Index) (h:torusShift n (v i) r=v j) (he:indexLength r≤E):
    apSign ap root (T.p i)*apSign ap (v i) r=apSign ap root (T.p j):=by
  rw [←T.endpoint i,←apSign_add,T.edge_lift hshort i j r h he]

end XuGap.ActualStationaryFixedPeriodShortChart948
end
#print axioms XuGap.ActualStationaryFixedPeriodShortChart948.short_lift_unique
#print axioms XuGap.ActualStationaryFixedPeriodShortChart948.RootedShortChart.same_vertex
#print axioms XuGap.ActualStationaryFixedPeriodShortChart948.RootedShortChart.edge_lift
#print axioms XuGap.ActualStationaryFixedPeriodShortChart948.RootedShortChart.edge_phase
