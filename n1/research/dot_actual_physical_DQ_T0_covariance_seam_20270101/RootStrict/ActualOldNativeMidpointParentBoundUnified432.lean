import ActualOldNativePhysicalParentMetricUnified432

/-! Actual old native midpoint windows on period 2N: double the
literal raw coordinate lift, then add the true signed difference
of positive stored axis midpoint offsets. No hard-two lattice.
Actual own window exterior has true parent separation r/25. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeFaceSelectorBall851
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (2*N.val):=⟨by positivity⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N

theorem actualOldRawLiftMidpoint432(i j:Col)(v:Fin 4→ℤ)
    (hv:torusShift (toNativeSite i.1.1) v=toNativeSite j.1.1):
    torusShift (actualOldOrdinaryMidpoint432 N i.1)
      (fun a=>2*v a+(if a=j.1.2 then 1 else 0)-(if a=i.1.2 then 1 else 0))=
        actualOldOrdinaryMidpoint432 N j.1:=by
  funext a
  let x:ℤ:=(coord i.1.1 a).val
  let y:ℤ:=(coord j.1.1 a).val
  have h:=congrFun hv a
  have he:((x+v a:ℤ):ZMod N.val)=(y:ZMod N.val):=by
    simpa [x,y,torusShift,toNativeSite,Int.cast_add,Int.cast_natCast] using h
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hdvd:((2*N.val:ℕ):ℤ)∣2*y-2*(x+v a):=by
    refine ⟨k,?_⟩
    push_cast
    linear_combination 2*hk
  have h2:((2*(x+v a):ℤ):ZMod (2*N.val))=((2*y:ℤ):ZMod (2*N.val)):=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hdvd
  simp only [torusShift,actualOldOrdinaryMidpoint432]
  push_cast
  dsimp [x,y] at h2
  push_cast at h2
  split <;> split <;> simp_all <;> linear_combination h2

theorem actualOldNativeMidpointParentBound432
    (hL:0<L)(hNM:N.val=L*M.val)(i j:Col):
    (nativeSupDist (actualOldOrdinaryMidpoint432 N i.1)
      (actualOldOrdinaryMidpoint432 N j.1):ℝ)≤
      2*(L:ℝ)*actualOldNativeColumnDist432 N M L i j+2*(L:ℝ)+1:=by
  classical
  let x:=i.1.1
  let y:=j.1.1
  let p:=nativeCenteredParent (m:=M.val) L x
  let q:=nativeCenteredParent (m:=M.val) L y
  let D:=nativeSupDist p q
  obtain ⟨z,hz,hzbound⟩:=nativeSupSpec p q
  let v:=fun a=>(L:ℤ)*z a+actualOldNativeCenteredOffset432 L y a-actualOldNativeCenteredOffset432 L x a
  let w:=fun a=>2*v a+(if a=j.1.2 then 1 else 0)-(if a=i.1.2 then 1 else 0)
  have hw:∀a,|w a|≤(2*L*(D+1)+1:ℕ):=by
    intro a
    have hx:=actualOldOffsetCenteredBounds432 L hL x a
    have hy:=actualOldOffsetCenteredBounds432 L hL y a
    have hza:=abs_le.mp (hzbound a)
    unfold w v
    apply abs_le.mpr
    push_cast
    split <;> split <;> constructor <;> nlinarith
  have hv:=actualOldNativeRawParentLift432 N M L hL hNM x y z hz
  have hM:=actualOldRawLiftMidpoint432 N i j v hv
  have hm:nativeSupDist (actualOldOrdinaryMidpoint432 N i.1)
      (actualOldOrdinaryMidpoint432 N j.1)≤2*L*(D+1)+1:=
    Nat.find_min' _ ⟨w,hM,hw⟩
  change (nativeSupDist (actualOldOrdinaryMidpoint432 N i.1)
    (actualOldOrdinaryMidpoint432 N j.1):ℝ)≤2*(L:ℝ)*(D:ℝ)+2*(L:ℝ)+1
  have hh:(nativeSupDist (actualOldOrdinaryMidpoint432 N i.1)
    (actualOldOrdinaryMidpoint432 N j.1):ℝ)≤2*(L:ℝ)*((D:ℝ)+1)+1:=by exact_mod_cast hm
  linarith

theorem actualOldNativeOwnWindowExterior432
    (hL:0<L)(hNM:N.val=L*M.val)(r:ℝ)(hr:200≤r)(i j:Col)
    (hj:j∉actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) i.1):
    r/25<actualOldNativeColumnDist432 N M L i j:=by
  classical
  have hmd:actualOldOrdinaryWindowRadius432 L r<
      nativeSupDist (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N j.1):=by
    simpa [actualOldOrdinaryMidpointWindow432,not_le] using hj
  have hb:=actualOldNativeMidpointParentBound432 N M L hL hNM i j
  have hLr:1≤(L:ℝ):=by exact_mod_cast hL
  have hr0:0≤(L:ℝ)*r/10:=by positivity
  have hfloor:(L:ℝ)*r/10<
      (actualOldOrdinaryWindowRadius432 L r:ℝ)+1:=by
    unfold actualOldOrdinaryWindowRadius432
    exact Nat.lt_floor_add_one _
  have hmd' : (actualOldOrdinaryWindowRadius432 L r:ℝ)+1≤
      (nativeSupDist (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N j.1):ℝ):=by
    exact_mod_cast hmd
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_left h (by positivity:0≤2*(L:ℝ)),
    mul_nonneg (by linarith:0≤r-200) (by linarith:0≤(L:ℝ)-1)]

end
end Step17Source.Occupied.Marked
