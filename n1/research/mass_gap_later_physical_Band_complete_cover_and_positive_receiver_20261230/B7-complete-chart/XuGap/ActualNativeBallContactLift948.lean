import XuGap.ActualNativeContactCoverChart948

/-! A literal overlap or nearest-neighbour contact between the actual
native balls gives the true center join displacement used by the
connected cover chart. -/
namespace XuGap.ActualNativeBallContactLift948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeContactCoverChart948
variable {n:ℕ}
noncomputable section

theorem actual_contact_center_lift (d:ℕ)(x y p q:Site n)
    (hp:p∈actualSiteBall d x)(hq:q∈actualSiteBall d y)
    (e:Index)(he:torusShift n p e=q)(hb:∀ i,|e i|≤1):
    ∃ r:Index,torusShift n x r=y ∧ ∀ i,|r i|≤(d:ℤ)+d+1:=by
  obtain ⟨r,hr,hbr⟩:=actual_lift_of_ball d x p hp
  obtain ⟨s,hs,hbs⟩:=actual_lift_of_ball d y q hq
  refine ⟨r+e-s,?_,?_⟩
  · rw [sub_eq_add_neg,←torusShift_add,←torusShift_add,hr,he,←hs,torusShift_add,add_neg_cancel,torusShift_zero]
  · intro i
    change |r i+e i-s i|≤(d:ℤ)+d+1
    have h1:|r i+e i-s i|≤|r i+e i|+|s i|:=by
      simpa [sub_eq_add_neg] using (abs_add_le (r i+e i) (-s i))
    have h2:|r i+e i|≤(d:ℤ)+1:=(abs_add_le _ _).trans (add_le_add (hbr i) (hb i))
    exact h1.trans (by linarith [hbs i])

theorem actual_ball_contact_join (d:ℕ)(K:Finset (Site n))
    (x y p q:Site n)(hx:x∈K)(hy:y∈K)
    (hp:p∈actualSiteBall d x)(hq:q∈actualSiteBall d y)
    (e:Index)(he:torusShift n p e=q)(hb:∀ i,|e i|≤1):
    contactJoin d K x y:=
  ⟨hx,hy,actual_contact_center_lift d x y p q hp hq e he hb⟩

end
end XuGap.ActualNativeBallContactLift948

#print axioms XuGap.ActualNativeBallContactLift948.actual_contact_center_lift
#print axioms XuGap.ActualNativeBallContactLift948.actual_ball_contact_join
