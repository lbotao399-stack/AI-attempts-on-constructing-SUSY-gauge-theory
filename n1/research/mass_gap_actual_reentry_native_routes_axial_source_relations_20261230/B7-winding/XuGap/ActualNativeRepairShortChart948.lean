import XuGap.ActualNativeRepairMarkRadius948

/-! Actual sup-coordinate chart on a complete short native repair
owner. Every true unit edge, including repeated/multiple edges,
has its correct lifted endpoint. No global torus equivalence. -/
namespace XuGap.ActualNativeRepairShortChart948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairComponentRoutes948
open XuGap.ActualNativeRepairMarkRadius948
variable {n:ℕ}
noncomputable section

theorem sup_lift_unique (x:Site n)(r s:Index)(R S:ℤ)
    (h:torusShift n x r=torusShift n x s)
    (hr:∀ i,|r i|≤R)(hs:∀ i,|s i|≤S)(hshort:R+S<(n:ℤ)):
    r=s:=by
  funext i
  by_contra! hne
  have he:(r i:ZMod n)=(s i:ZMod n):=add_left_cancel (congrFun h i)
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub (r i) (s i) n).mp he
  have hk0:k≠0:=by
    intro h0
    rw [h0,mul_zero,sub_eq_zero] at hk
    exact hne hk.symm
  have hb:n≤(s i-r i).natAbs:=by
    rw [hk,Int.natAbs_mul,Int.natAbs_ofNat]
    exact Nat.le_mul_of_pos_right n (by omega)
  have hri:=abs_le.mp (hr i)
  have hsi:=abs_le.mp (hs i)
  omega

def ownerBound (b:ℕ)(S:Finset (Site n)):ℤ:=((b:ℤ)+b)*((S.card-1:ℕ):ℤ)+b

structure HeldOwnerChart (b:ℕ)(S:Finset (Site n))(x:Site n) where
  lift : {y:Site n // y∈padded b S}→Index
  endpoint : ∀ y,torusShift n x (lift y)=y.val
  bound : ∀ y i,|lift y i|≤ownerBound b S

theorem actual_owner_chart (b:ℕ)(S:Finset (Site n))
    (hc:∀ x∈S,∀ y∈S,Relation.ReflTransGen (markJoin b S) x y)
    (x:Site n)(hx:x∈S):Nonempty (HeldOwnerChart b S x):=by
  classical
  have he:∀ y:{y:Site n // y∈padded b S},∃ r:Index,torusShift n x r=y.val ∧
      ∀ i,|r i|≤ownerBound b S:=fun y=>actual_owner_radius b S hc x y.val hx y.property
  choose f hf using he
  exact ⟨⟨f,fun y=>(hf y).1,fun y=>(hf y).2⟩⟩

theorem HeldOwnerChart.edge (b:ℕ)(S:Finset (Site n))(x:Site n)
    (T:HeldOwnerChart b S x)(hshort:2*ownerBound b S+1<(n:ℤ))
    (u v:{y:Site n // y∈padded b S})(e:Index)
    (he:torusShift n u.val e=v.val)(hb:∀ i,|e i|≤1):
    T.lift u+e=T.lift v:=by
  have h:torusShift n x (T.lift u+e)=torusShift n x (T.lift v):=by
    rw [←torusShift_add,T.endpoint,he,T.endpoint]
  apply sup_lift_unique x _ _ (ownerBound b S+1) (ownerBound b S) h
  · intro i
    change |T.lift u i+e i|≤ownerBound b S+1
    exact (abs_add_le _ _).trans (add_le_add (T.bound u i) (hb i))
  · exact T.bound v
  · omega

theorem HeldOwnerChart.root_zero (b:ℕ)(S:Finset (Site n))(x:Site n)
    (T:HeldOwnerChart b S x)(hx:x∈padded b S)(hshort:ownerBound b S<(n:ℤ)):
    T.lift ⟨x,hx⟩=0:=by
  apply sup_lift_unique x _ _ (ownerBound b S) 0
  · rw [T.endpoint,torusShift_zero]
  · exact T.bound _
  · simp
  · omega

theorem bad_chart_mark_price (b:ℕ)(S:Finset (Site n))(hs:S.Nonempty)
    (hbad:¬ 2*ownerBound b S+1<(n:ℤ)):
    (n:ℤ)≤4*(b:ℤ)*(S.card:ℤ)+1:=by
  have hS:S.card≠0:=Finset.card_ne_zero.mpr hs
  have hc:((S.card-1:ℕ):ℤ)=(S.card:ℤ)-1:=by omega
  have hb:0≤(b:ℤ):=by positivity
  unfold ownerBound at hbad
  rw [hc] at hbad
  nlinarith

end
end XuGap.ActualNativeRepairShortChart948

#print axioms XuGap.ActualNativeRepairShortChart948.sup_lift_unique
#print axioms XuGap.ActualNativeRepairShortChart948.actual_owner_chart
#print axioms XuGap.ActualNativeRepairShortChart948.HeldOwnerChart.edge
#print axioms XuGap.ActualNativeRepairShortChart948.HeldOwnerChart.root_zero
#print axioms XuGap.ActualNativeRepairShortChart948.bad_chart_mark_price
