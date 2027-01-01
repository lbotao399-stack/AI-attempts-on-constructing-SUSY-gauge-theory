import Step05ActualNativeRectangleParentMember432

/-! Exact stationary rectangle of the original ordinary A0
source, radius (J+3)L-1, its true ordered draws retained.
The literal raw parent/center geometry is used; no artificial
patch extent or independently sampled coarse frame. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)

def rawTopNativeStationaryRadius432:ℕ:=(step.J+3)*step.L-1

abbrev RawTopNativeStationaryRect432:=Fin 4→Fin (2*rawTopNativeStationaryRadius432 step+1)

instance : Nonempty (RawTopNativeStationaryRect432 step):=⟨fun _=>⟨0,by positivity⟩⟩

def rawTopNativeStationaryRectLift432(i:RawTopNativeStationaryRect432 step):LiftVector:=
  fun k=>((i k).val:ℤ)-(rawTopNativeStationaryRadius432 step:ℤ)

def rawTopNativeStationaryRectRoot432:RawTopNativeStationaryRect432 step:=
  fun _=>⟨rawTopNativeStationaryRadius432 step,by omega⟩

theorem rawTopNativeStationaryRectLiftBounds432(i:RawTopNativeStationaryRect432 step)(k:Fin 4):
    |rawTopNativeStationaryRectLift432 step i k|≤(rawTopNativeStationaryRadius432 step:ℤ):=by
  have h:=(i k).isLt
  unfold rawTopNativeStationaryRectLift432
  apply abs_le.mpr
  omega

theorem rawTopNativeStationaryRectLiftInj432:Function.Injective (rawTopNativeStationaryRectLift432 step):=by
  intro i j h
  funext k
  apply Fin.ext
  have he:=congrFun h k
  unfold rawTopNativeStationaryRectLift432 at he
  omega

def rawTopNativeStationaryRectMember432(z:LiftVector)(hz:∀k,|z k|≤(rawTopNativeStationaryRadius432 step:ℤ)):
    RawTopNativeStationaryRect432 step:=
  fun k=>⟨(z k+(rawTopNativeStationaryRadius432 step:ℤ)).toNat,by
    have h:=abs_le.mp (hz k);omega⟩

theorem rawTopNativeStationaryRectMemberLift432(z:LiftVector)(hz:∀k,|z k|≤(rawTopNativeStationaryRadius432 step:ℤ)):
    rawTopNativeStationaryRectLift432 step (rawTopNativeStationaryRectMember432 step z hz)=z:=by
  funext k
  unfold rawTopNativeStationaryRectLift432 rawTopNativeStationaryRectMember432
  have h:=abs_le.mp (hz k)
  change (↑((z k+(rawTopNativeStationaryRadius432 step:ℤ)).toNat):ℤ)-_=z k
  rw [Int.toNat_of_nonneg (by omega)]
  omega

theorem rawTopNativeStationaryDrawBound432(d:ActualFirstVariableOffsetChoice step.L step.J)(k:Fin 4):
    |actualFirstVariableOffset step.L step.J d k|≤(rawTopNativeStationaryRadius432 step:ℤ):=by
  have hL:0<step.L:=step.hL
  have hslot(j:Fin step.J):|((d j k).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|≤(step.L:ℤ):=by
    have hj:=(d j k).isLt
    apply abs_le.mpr
    omega
  change |∑j:Fin step.J,(((d j k).val:ℤ)-(((step.L-1)/2:ℕ):ℤ))|≤_
  calc
    _≤∑j:Fin step.J,|((d j k).val:ℤ)-(((step.L-1)/2:ℕ):ℤ)|:=Finset.abs_sum_le_sum_abs _ _
    _≤∑j:Fin step.J,(step.L:ℤ):=Finset.sum_le_sum fun j _=>hslot j
    _=(step.J:ℤ)*(step.L:ℤ):=by simp [nsmul_eq_mul]
    _≤_:=by
      unfold rawTopNativeStationaryRadius432
      have h:(0:ℤ)<step.L:=by exact_mod_cast hL
      have hp:1≤(step.J+3)*step.L:=Nat.succ_le_of_lt (Nat.mul_pos (by omega) hL)
      rw [Nat.cast_sub hp]
      push_cast
      nlinarith

def rawTopNativeStationaryTable432(hNM:N.val=step.L*M.val)(order:Site M.val→FrameOrder):
    ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=RawTopNativeStationaryRect432 step) where
  periodFit:=hNM
  lift:=rawTopNativeStationaryRectLift432 step
  r0:=rawTopNativeStationaryRectRoot432 step
  member:=fun d=>rawTopNativeStationaryRectMember432 step (actualFirstVariableOffset step.L step.J d) (rawTopNativeStationaryDrawBound432 step d)
  rootLift:=by funext k;simp [rawTopNativeStationaryRectLift432,rawTopNativeStationaryRectRoot432]
  memberLift:=fun d=>rawTopNativeStationaryRectMemberLift432 step _ _
  order:=order
  z:=fun _=>0

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeStationaryTable432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option quotPrecheck false
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (order:Site M.val→FrameOrder)
local notation "Rect" => RawTopNativeStationaryRect432 step
local notation "D" => ActualFirstVariableOffsetChoice step.L step.J
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
local notation "T" => rawTopNativeStationaryTable432 step hNM order
local notation "decodeA" => (fun (_:Site M.val)(x:Rect×FrameOrder)=>x)
local notation "mem" => (fun (_:Link M.val)(d:D)=>(rawTopNativeStationaryTable432 step hNM order).member d)
local notation "decodeB" => (fun (_:Link M.val)(d:D)=>d)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn

theorem rawTopNativeCanonicalRectangleQ0Positive432
    (a:Site M.val→Rect×FrameOrder)(b:Link M.val→D)(hδQ:δQ≤1)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hN:2*rawTopNativeStationaryRadius432 step<N.val)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκold:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcd:0<row.cdfine)(hκ:0<step.κ):
    ∃rad:ℝ,0<rad∧
      (rawTopOriginalQ0432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ steps row cut).PosDef:=by
  have hP:step.L≤rawTopNativeStationaryRadius432 step:=by
    unfold rawTopNativeStationaryRadius432
    have hh:=Nat.mul_le_mul_right step.L (show 2≤step.J+3 by omega)
    have :=step.hL
    omega
  have hParent:=rawTopNativeRectangleParentMember432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn
    (rawTopNativeStationaryRadius432 step) hP hN (rawTopNativeStationaryRectLiftBounds432 step) (rawTopNativeStationaryRectLiftInj432 step)
    (fun z hz=>⟨rawTopNativeStationaryRectMember432 step z hz,rawTopNativeStationaryRectMemberLift432 step z hz⟩)
  exact rawTopActualNativeQ0HistoryPositive432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn a b hδQ
    hδ hsmall hQpos steps row cut J hA hJ κmin hmin hκold hRow hcd hκ (fun _ _=>rfl) hParent

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCanonicalRectangleQ0Positive432
