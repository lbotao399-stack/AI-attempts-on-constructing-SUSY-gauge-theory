import XuGap.ActualNativeRepairLongPathCover948

/-! A small complete connected native cover implies a consistent
true coordinate chart. This is a direct contrapositive long-support
price, not a converse to the sufficient mark-count bound. -/
namespace XuGap.ActualNativeRepairCoverChart948
open XuGap.ActualNativeTorusWeight XuGap.ActualNativeHaarWeights
open XuGap.ActualU03NativeConnectedCoverCard948
open XuGap.ActualNativeRepairProjectedPadding948
open XuGap.ActualNativeRepairBallRoutes948
open XuGap.ActualNativeRepairShortChart948
open XuGap.ActualNativeRepairOwnerPathWinding948
open XuGap.ActualNativeRepairWindingCoordinate948
open XuGap.ActualNativeRepairLongPathCover948
variable {n:ℕ}
noncomputable section

theorem actual_ball_zero (x:Site n):actualSiteBall 0 x={x}:=by
  classical
  ext y
  constructor
  · intro hy
    obtain ⟨r,hr,hb⟩:=actual_lift_of_ball 0 x y hy
    have h0:r=0:=by
      funext i
      change r i=0
      have hh:=abs_le.mp (hb i)
      omega
    rw [h0,torusShift_zero] at hr
    exact Finset.mem_singleton.mpr hr.symm
  · intro hy
    rw [Finset.mem_singleton.mp hy]
    exact actual_ball_self 0 x

theorem actual_padding_zero (C:Finset (Site n)):padded 0 C=C:=by
  classical
  ext y
  simp [padded,actual_ball_zero]

theorem owner_path_append (b:ℕ)(C:Finset (Site n))
    {u v w:OwnerSite b C}{l m:List Index}
    (p:OwnerPath b C u v l)(q:OwnerPath b C v w m):
    OwnerPath b C u w (l++m):=by
  induction p with
  | nil u=>exact q
  | cons he hb p ih=>exact OwnerPath.cons he hb (ih q)

theorem native_route_owner_path (b:ℕ)(C:Finset (Site n)){x y:Site n}
    (h:Relation.ReflTransGen (nativeStepIn (padded b C)) x y)
    (hx:x∈padded b C)(hy:y∈padded b C):
    ∃ l:List Index,OwnerPath b C ⟨x,hx⟩ ⟨y,hy⟩ l:=by
  induction h with
  | refl=>exact ⟨[],OwnerPath.nil _⟩
  | @tail u v _ hst ih=>
    have hu:=hst.1
    obtain ⟨l,hl⟩:=ih hu
    obtain ⟨_,_,i,s,hs,he⟩:=hst
    have hb:∀ j,|axisOffset i s j|≤1:=by
      intro j
      by_cases hj:j=i
      · rcases hs with h|h <;> simp [axisOffset,hj,h]
      · simp [axisOffset,hj]
    exact ⟨l++[axisOffset i s],owner_path_append b C hl (OwnerPath.cons he hb (OwnerPath.nil _))⟩

structure CoverChart (b R:ℕ)(C:Finset (Site n))(x:OwnerSite b C) where
  lift : OwnerSite b C→Index
  endpoint : ∀ y,torusShift n x.val (lift y)=y.val
  bound : ∀ y i,|lift y i|<(R:ℤ)


theorem actual_small_cover_chart (b d R:ℕ)(C K:Finset (Site n))
    (hcover:padded b C⊆K.biUnion fun x=>actualSiteBall d x)
    (hsmall:K.card*(2*d+1)≤R)(hR:R<n)
    (x:OwnerSite b C)
    (hc:∀ y:OwnerSite b C,Relation.ReflTransGen (nativeStepIn (padded b C)) x.val y.val):
    Nonempty (CoverChart b R C x):=by
  classical
  have he:∀ y:OwnerSite b C,∃ r:Index,torusShift n x.val r=y.val ∧ ∀ i,|r i|<(R:ℤ):=by
    intro y
    obtain ⟨l,hl⟩:=native_route_owner_path b C (hc y) x.property y.property
    refine ⟨l.sum,path_endpoint b C hl,?_⟩
    intro i
    by_contra! hbad
    have hex:∃ s:ℤ,(s=1∨s= -1) ∧ (R:ℤ)≤s*(l.sum i):=by
      by_cases hpos:0≤l.sum i
      · rw [abs_of_nonneg hpos] at hbad
        exact ⟨1,Or.inl rfl,by omega⟩
      · rw [abs_of_nonpos (le_of_not_ge hpos)] at hbad
        exact ⟨-1,Or.inr rfl,by omega⟩
    obtain ⟨s,hs,hspan⟩:=hex
    have hp:=actual_long_path_cover_price b d C K hcover hl i s hs R hR hspan
    omega
  choose f hf using he
  exact ⟨⟨f,fun y=>(hf y).1,fun y=>(hf y).2⟩⟩

theorem CoverChart.edge {b R:ℕ}{C:Finset (Site n)}{x:OwnerSite b C}
    (T:CoverChart b R C x)(hshort:2*(R:ℤ)+1<(n:ℤ))
    (u v:OwnerSite b C)(e:Index)(he:torusShift n u.val e=v.val)(hb:∀ i,|e i|≤1):
    T.lift u+e=T.lift v:=by
  have h:torusShift n x.val (T.lift u+e)=torusShift n x.val (T.lift v):=by
    rw [←torusShift_add,T.endpoint,he,T.endpoint]
  apply sup_lift_unique x.val _ _ ((R:ℤ)+1) (R:ℤ) h
  · intro i
    change |T.lift u i+e i|≤(R:ℤ)+1
    exact (abs_add_le _ _).trans (add_le_add (T.bound u i).le (hb i))
  · intro i; exact (T.bound v i).le
  · omega

theorem no_small_chart_cover_price (b d R:ℕ)(C K:Finset (Site n))
    (hcover:padded b C⊆K.biUnion fun x=>actualSiteBall d x)
    (hR:R<n)(x:OwnerSite b C)
    (hc:∀ y:OwnerSite b C,Relation.ReflTransGen (nativeStepIn (padded b C)) x.val y.val)
    (hn:¬Nonempty (CoverChart b R C x)):
    R<K.card*(2*d+1):=by
  by_contra! h
  exact hn (actual_small_cover_chart b d R C K hcover h hR x hc)

end
end XuGap.ActualNativeRepairCoverChart948

#print axioms XuGap.ActualNativeRepairCoverChart948.actual_padding_zero
#print axioms XuGap.ActualNativeRepairCoverChart948.native_route_owner_path
#print axioms XuGap.ActualNativeRepairCoverChart948.actual_small_cover_chart
#print axioms XuGap.ActualNativeRepairCoverChart948.CoverChart.edge
#print axioms XuGap.ActualNativeRepairCoverChart948.no_small_chart_cover_price
