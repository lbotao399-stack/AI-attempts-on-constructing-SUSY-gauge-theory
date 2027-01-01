import ActualOldNativeMidpointParentBoundUnified432
import ActualOldNativeSignedParentMetric432
/-! Actual midpoint window INTERIOR implies a physical parent radius,
reverse to the existing exterior bound. Strip doubled midpoint parity
by the actual torus congruence, retain true stored direction offset. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
 XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance b1RatioMidpointInteriorRadiusN : NeZero N.val:=⟨N.ne_zero⟩
local instance b1RatioMidpointInteriorRadiusM : NeZero M.val:=⟨M.ne_zero⟩
local instance b1RatioMidpointInteriorRadius2N : NeZero (2*N.val):=⟨by positivity⟩
local instance b1RatioMidpointInteriorRadiusMetric : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
theorem actualOldNativeMidpointRawReverse432(i j:Col):
    nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1)≤
      nativeSupDist (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N j.1)+1:=by
  classical
  let D:=nativeSupDist (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N j.1)
  obtain ⟨w,hw,hwB⟩:=nativeSupSpec (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N j.1)
  let x:=fun a:Fin 4=>(coord i.1.1 a).val
  let y:=fun a:Fin 4=>(coord j.1.1 a).val
  let si:=fun a:Fin 4=>(if a=i.1.2 then 1 else 0:ℤ)
  let sj:=fun a:Fin 4=>(if a=j.1.2 then 1 else 0:ℤ)
  have hk(a:Fin 4):∃k:ℤ,2*(y a:ℤ)+sj a-(2*(x a:ℤ)+si a+w a)=(2*N.val:ℕ)*k:=by
    have h:=congrFun hw a
    have he:((2*(x a:ℤ)+si a+w a:ℤ):ZMod (2*N.val))=
        ((2*(y a:ℤ)+sj a:ℤ):ZMod (2*N.val)):=by
      simpa [x,y,si,sj,torusShift,actualOldOrdinaryMidpoint432,Int.cast_add,Int.cast_natCast] using h
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  choose k hEq using hk
  let v:=fun a:Fin 4=>(y a:ℤ)-(x a:ℤ)-(N.val:ℤ)*k a
  have hv:torusShift (toNativeSite i.1.1) v=toNativeSite j.1.1:=by
    funext a
    have hd:(N.val:ℤ)∣(y a:ℤ)-((x a:ℤ)+v a):=by
      refine ⟨k a,?_⟩
      dsimp [v]
      ring
    have he:(((x a:ℤ)+v a:ℤ):ZMod N.val)=((y a:ℤ):ZMod N.val):=
      (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr hd
    simpa [x,y,toNativeSite,torusShift,Int.cast_add,Int.cast_natCast] using he
  have hvB:∀a,|v a|≤(D+1:ℕ):=by
    intro a
    have h2:2*v a=w a+si a-sj a:=by
      dsimp [v]
      have hh:=hEq a
      push_cast at hh
      linarith
    have hb:=abs_le.mp (hwB a)
    change -(D:ℤ)≤w a∧w a≤D at hb
    unfold si sj at h2
    apply abs_le.mpr
    push_cast
    split at h2 <;> split at h2 <;> constructor <;> linarith
  exact Nat.find_min' _ ⟨v,hv,hvB⟩
theorem actualOldNativeOwnWindowInterior432(hL:0<L)(hNM:N.val=L*M.val)(r:ℝ)(hr:0≤r)
    (i j:Col)(hj:j∈actualOldOrdinaryMidpointWindow432 N (actualOldOrdinaryWindowRadius432 L r) i.1):
    actualOldNativeColumnDist432 N M L i j≤r/10+2:=by
  have hD:nativeSupDist (actualOldOrdinaryMidpoint432 N i.1) (actualOldOrdinaryMidpoint432 N j.1)≤
      actualOldOrdinaryWindowRadius432 L r:=by simpa [actualOldOrdinaryMidpointWindow432] using hj
  have hraw:=actualOldNativeMidpointRawReverse432 N i j
  have hP:=actualOldNativeParentSupDist432 L hL hNM i.1.1 j.1.1
  have hLr:0<(L:ℝ):=by exact_mod_cast hL
  have hL1:1≤(L:ℝ):=by exact_mod_cast hL
  have hfloor:(actualOldOrdinaryWindowRadius432 L r:ℝ)≤(L:ℝ)*r/10:=by
    unfold actualOldOrdinaryWindowRadius432
    exact Nat.floor_le (by positivity)
  have hraw':(nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1):ℝ)≤(L:ℝ)*r/10+1:=by
    exact (by exact_mod_cast (hraw.trans (Nat.add_le_add_right hD 1)) :
      (nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1):ℝ)≤(actualOldOrdinaryWindowRadius432 L r:ℝ)+1).trans (by linarith)
  change (nativeSupDist (nativeCenteredParent (m:=M.val) L i.1.1) (nativeCenteredParent (m:=M.val) L j.1.1):ℝ)≤r/10+2
  have hp':(nativeSupDist (nativeCenteredParent (m:=M.val) L i.1.1) (nativeCenteredParent (m:=M.val) L j.1.1):ℝ)≤((nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1)/L:ℕ):ℝ)+1:=by exact_mod_cast hP
  have hd:((nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1)/L:ℕ):ℝ)≤
      (nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1):ℝ)/(L:ℝ):=by
    apply (le_div_iff₀ hLr).2
    exact_mod_cast Nat.div_mul_le_self _ L
  have hh:(nativeSupDist (toNativeSite i.1.1) (toNativeSite j.1.1):ℝ)/(L:ℝ)≤r/10+1:=by
    apply (div_le_iff₀ hLr).2
    nlinarith
  exact hp'.trans (by linarith)
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeMidpointRawReverse432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOwnWindowInterior432
