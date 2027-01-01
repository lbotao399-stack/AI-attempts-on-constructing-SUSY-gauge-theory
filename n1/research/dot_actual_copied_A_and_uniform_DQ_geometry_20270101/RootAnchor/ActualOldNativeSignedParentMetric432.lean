import ActualOldNativeAllChannelAnchorShell432

/-! Exact signed affine coordinate shift and true centered quotient on
the physical periodic lattice. A fine sup displacement d costs at most
floor(d/L)+1 in the coarse parent metric, including the period wrap.
Consequently the literal common signed anchor metric is compatible with
the original fine Fourier contour distance, with no volume factor. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]

theorem actualOldNativeAffineSignedSupDistLe432
    (h:ActualOldNativeAffineChannel432)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    nativeSupDist (toNativeSite (actualOldNativeAffineSignedSite432 h x))
      (toNativeSite (actualOldNativeAffineSignedSite432 h y))≤nativeSupDist (toNativeSite x) (toNativeSite y):=by
  classical
  obtain ⟨v,hv,hb⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
  let w:Index:=fun j=>if h.2 (h.1.symm j) then v (h.1.symm j) else -v (h.1.symm j)
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨w,?_,?_⟩
  · funext j
    have hj:=congr_fun hv (h.1.symm j)
    unfold torusShift at hj ⊢
    unfold actualOldNativeAffineSignedSite432 toNativeSite
    rw [fromNativeSiteCoord,fromNativeSiteCoord]
    by_cases he:h.2 (h.1.symm j)=true
    · simpa [w,he,toNativeSite] using hj
    · have hf:h.2 (h.1.symm j)=false:=Bool.eq_false_iff.mpr he
      simpa [hf,w,toNativeSite,Int.cast_neg,neg_add,add_comm] using congrArg Neg.neg hj
  · intro j
    by_cases he:h.2 (h.1.symm j)=true
    · simpa [w,he] using hb (h.1.symm j)
    · have hf:h.2 (h.1.symm j)=false:=Bool.eq_false_iff.mpr he
      simpa [w,hf,abs_neg] using hb (h.1.symm j)

variable {m:ℕ}[NeZero m]
theorem actualOldNativeParentShiftCoord432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n)
    (v:Index)(hv:torusShift (toNativeSite x) v=toNativeSite y)(i:Fin 4):
    nativeCenteredParent (m:=m) L y i=nativeCenteredParent (m:=m) L x i+
      (((((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ))%(L:ℤ)+v i)/(L:ℤ):ZMod m):=by
  let u:ℤ:=(coord x i).val
  let z:ℤ:=(coord y i).val
  let c:ℤ:=((L-1)/2:ℕ)
  let s:ℤ:=v i
  have hcast:(z:ZMod n)=((u+s:ℤ):ZMod n):=by
    have h:=congr_fun hv i
    simpa [torusShift,toNativeSite,u,z,s,Int.cast_add] using h.symm
  obtain ⟨k,hk⟩:(n:ℤ)∣(u+s-z):=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hcast
  have hN:(n:ℤ)=(L:ℤ)*(m:ℤ):=by exact_mod_cast hn
  rw [hN] at hk
  have hpos:0<(L:ℤ):=by exact_mod_cast hL
  have hq:((u+c)%(L:ℤ))+(L:ℤ)*((u+c)/(L:ℤ))=u+c:=Int.emod_add_mul_ediv _ _
  have he:z+c=(u+c)%(L:ℤ)+s+(L:ℤ)*((u+c)/(L:ℤ)-(m:ℤ)*k):=by nlinarith [hq,hk]
  have hd:(z+c)/(L:ℤ)=((u+c)%(L:ℤ)+s)/(L:ℤ)+(u+c)/(L:ℤ)-(m:ℤ)*k:=by
    rw [he,Int.add_mul_ediv_left _ _ hpos.ne']
    ring
  change (((((coord y i).val+(L-1)/2)/L):ℕ):ZMod m)=
    (((((coord x i).val+(L-1)/2)/L):ℕ):ZMod m)+_
  have hyCast:((((coord y i).val+(L-1)/2)/L:ℕ):ZMod m)=(((z+c)/(L:ℤ):ℤ):ZMod m):=by
    rw [←Int.cast_natCast]
    congr 1
  have hxCast:((((coord x i).val+(L-1)/2)/L:ℕ):ZMod m)=(((u+c)/(L:ℤ):ℤ):ZMod m):=by
    rw [←Int.cast_natCast]
    congr 1
  rw [hyCast,hxCast]
  rw [hd]
  simp [u,c,s,Int.cast_sub,Int.cast_add,Int.cast_mul,add_comm,add_left_comm,add_assoc]

theorem actualOldNativeParentSupDist432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    nativeSupDist (nativeCenteredParent (m:=m) L x) (nativeCenteredParent (m:=m) L y)≤
      nativeSupDist (toNativeSite x) (toNativeSite y)/L+1:=by
  classical
  let d:=nativeSupDist (toNativeSite x) (toNativeSite y)
  obtain ⟨v,hv,hb⟩:=nativeSupSpec (toNativeSite x) (toNativeSite y)
  let w:Index:=fun i=>((((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ))%(L:ℤ)+v i)/(L:ℤ)
  apply Nat.find_min' (existsRadius _ _)
  refine ⟨w,?_,?_⟩
  · funext i
    exact (actualOldNativeParentShiftCoord432 L hL hn x y v hv i).symm
  · intro i
    let a:ℤ:=(((coord x i).val:ℤ)+(((L-1)/2:ℕ):ℤ))%(L:ℤ)
    have hpos:0<(L:ℤ):=by exact_mod_cast hL
    have ha0:0≤a:=Int.emod_nonneg _ hpos.ne'
    have ha1:a<(L:ℤ):=Int.emod_lt_of_pos _ hpos
    have hdmod:((d%L:ℕ):ℤ)<(L:ℤ):=by
      exact_mod_cast Nat.mod_lt d hL
    have hdeq:(d:ℤ)=((d%L:ℕ):ℤ)+(L:ℤ)*((d/L:ℕ):ℤ):=by exact_mod_cast (Nat.mod_add_div d L).symm
    have hb':|v i|≤(d:ℤ):=hb i
    have hlo: -(((d/L:ℕ):ℤ)+1)*(L:ℤ)≤a+v i:=by
      nlinarith only [neg_le_of_abs_le hb',hdmod,hdeq,ha0]
    have hhi:a+v i<(((d/L:ℕ):ℤ)+2)*(L:ℤ):=by
      nlinarith only [le_of_abs_le hb',hdmod,hdeq,ha1]
    have hlow: -(((d/L:ℕ):ℤ)+1)≤(a+v i)/(L:ℤ):=(Int.le_ediv_iff_mul_le hpos).2 hlo
    have hhigh:(a+v i)/(L:ℤ)<((d/L:ℕ):ℤ)+2:=(Int.ediv_lt_iff_lt_mul hpos).2 hhi
    change |(a+v i)/(L:ℤ)|≤((d/L+1:ℕ):ℤ)
    push_cast
    exact abs_le.mpr ⟨hlow,by omega⟩

local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
theorem actualOldNativeSignedParentMetric432
    (L:ℕ)(hL:0<L)(hn:n=L*m)(h:ActualOldNativeAffineChannel432)(x y:XuGap.ActualFiniteSU2OverlapU01.Site n):
    dist (nativeCenteredParent (m:=m) L (actualOldNativeAffineSignedSite432 h x))
      (nativeCenteredParent (m:=m) L (actualOldNativeAffineSignedSite432 h y))≤
      (nativeSupDist (toNativeSite x) (toNativeSite y):ℝ)/(L:ℝ)+1:=by
  let d:=nativeSupDist (toNativeSite x) (toNativeSite y)
  have hs:=actualOldNativeAffineSignedSupDistLe432 h x y
  have hp:=actualOldNativeParentSupDist432 L hL hn (actualOldNativeAffineSignedSite432 h x) (actualOldNativeAffineSignedSite432 h y)
  have hn':nativeSupDist (nativeCenteredParent (m:=m) L (actualOldNativeAffineSignedSite432 h x))
      (nativeCenteredParent (m:=m) L (actualOldNativeAffineSignedSite432 h y))≤d/L+1:=
    hp.trans (Nat.add_le_add_right (Nat.div_le_div_right hs) 1)
  change (nativeSupDist _ _:ℝ)≤(d:ℝ)/(L:ℝ)+1
  have hd:((d/L:ℕ):ℝ)≤(d:ℝ)/(L:ℝ):=by
    apply (le_div_iff₀ (by exact_mod_cast hL : 0<(L:ℝ))).2
    exact_mod_cast Nat.div_mul_le_self d L
  exact (by exact_mod_cast hn' : (nativeSupDist _ _:ℝ)≤((d/L:ℕ):ℝ)+1).trans (by linarith)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSignedParentMetric432
