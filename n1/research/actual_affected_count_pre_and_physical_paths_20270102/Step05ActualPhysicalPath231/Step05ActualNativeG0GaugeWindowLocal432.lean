import Step05ActualNativeGaugeLiftedCell432

/-! Exact G0 common-window registration at all sufficiently large
actual periods. The same explicit integer stencil acts on both
original fine grids, including actual centered residues. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators
variable {N M N' M':ℕ+}
local instance gaugeLocN:NeZero N.val:=⟨N.ne_zero⟩
local instance gaugeLocM:NeZero M.val:=⟨M.ne_zero⟩
local instance gaugeLocN':NeZero N'.val:=⟨N'.ne_zero⟩
local instance gaugeLocM':NeZero M'.val:=⟨M'.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}{hNM':N'.val=step.L*M'.val}
local notation "L"=>step.L

theorem rawTopNativeGaugeWindowFineLift432(P:ℕ)(hn:2*P<M.val)(q:RawTopNativeGaugePhysicalWindow432 L P):
    rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn q=
      rawTopNativeLiftedGaugeSlot432 N
        (rawTopNativeGaugeLiftedCellCoord432 L (rawTopNativeLiftWindowCoord432 P q.1) q.2.1) q.2.2:=
  rawTopNativeGaugeLiftedCell432 (hNM:=hNM) _ _ _

theorem rawTopNativeGaugeWindowLiftBound432(P:ℕ)(q:RawTopNativeGaugePhysicalWindow432 L P)(i:Fin 4):
    |rawTopNativeGaugeLiftedCellCoord432 L (rawTopNativeLiftWindowCoord432 P q.1) q.2.1 i|≤
      ((L*P+L:ℕ):ℤ):=by
  unfold rawTopNativeGaugeLiftedCellCoord432 actualCenteredMidResidue
  have hq:=rawTopNativeLiftWindowCoordBound432 P q.1 i
  have hr:(q.2.1 i).val<L:=(q.2.1 i).isLt
  have hc:(L-1)/2≤L:=by omega
  have hL:0≤(L:ℤ):=by positivity
  have hrZ:((q.2.1 i).val:ℤ)<(L:ℤ):=by exact_mod_cast hr
  have hcZ:(((L-1)/2:ℕ):ℤ)≤(L:ℤ):=by exact_mod_cast hc
  have hp:|(L:ℤ)*rawTopNativeLiftWindowCoord432 P q.1 i|≤(L:ℤ)*P:=by
    rw [abs_mul,abs_of_nonneg hL]
    exact mul_le_mul_of_nonneg_left hq hL
  have hh:(|((q.2.1 i).val:ℤ)-(((L-1)/2:ℕ):ℤ)|)≤(L:ℤ):=by
    rw [abs_le]
    constructor <;> omega
  calc
    _≤|(L:ℤ)*rawTopNativeLiftWindowCoord432 P q.1 i|+
       |((q.2.1 i).val:ℤ)-(((L-1)/2:ℕ):ℤ)|:=abs_add_le _ _
    _≤(L:ℤ)*P+(L:ℤ):=add_le_add hp hh
    _=_:=by norm_cast

theorem rawTopNativeG0GaugeWindowLocal432(P:ℕ)(hn:2*P<M.val)(hm:2*P<M'.val)
    (hN:2*(L*P+L+1)<N.val)(hN':2*(L*P+L+1)<N'.val)
    (q s:RawTopNativeGaugePhysicalWindow432 L P):
    rawTopOriginalG0432 N step (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn q)
      (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM) P hn s)=
    rawTopOriginalG0432 N' step (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm q)
      (rawTopNativeGaugePhysicalWindowEmbed432 (hNM:=hNM') P hm s):=by
  classical
  rw [rawTopNativeGaugeWindowFineLift432,rawTopNativeGaugeWindowFineLift432,
      rawTopNativeGaugeWindowFineLift432,rawTopNativeGaugeWindowFineLift432]
  let x:=rawTopNativeGaugeLiftedCellCoord432 L (rawTopNativeLiftWindowCoord432 P q.1) q.2.1
  let z:=rawTopNativeGaugeLiftedCellCoord432 L (rawTopNativeLiftWindowCoord432 P s.1) s.2.1
  let B:=L*P+L+1
  have hx:∀i,|x i|≤(B:ℤ):=fun i=>(rawTopNativeGaugeWindowLiftBound432 (step:=step) P q i).trans (by unfold B;omega)
  have hz:∀i,|z i|≤(B:ℤ):=fun i=>(rawTopNativeGaugeWindowLiftBound432 (step:=step) P s i).trans (by unfold B;omega)
  have hNbr:∀t:Step,∀i,|rawTopNativeLiftedStepEnd432 x t i|≤(B:ℤ):=by
    intro t i
    have h:=rawTopNativeGaugeWindowLiftBound432 (step:=step) P q i
    change |x i|≤((L*P+L:ℕ):ℤ) at h
    cases t with
    | inl j=>
      by_cases hj:i=j
      · subst i
        simp [rawTopNativeLiftedStepEnd432,signedNet,B]
        have ht:=abs_add_le (x j) (1:ℤ)
        norm_num at ht
        omega
      · simp [rawTopNativeLiftedStepEnd432,signedNet,hj,eq_comm,B]
        omega
    | inr j=>
      by_cases hj:i=j
      · subst i
        simp [rawTopNativeLiftedStepEnd432,signedNet,B]
        have ht:=abs_add_le (x j) (-1:ℤ)
        norm_num at ht
        omega
      · simp [rawTopNativeLiftedStepEnd432,signedNet,hj,eq_comm,B]
        omega
  rw [rawTopNativeG0LiftedStencil432 N step B hN x z q.2.2 s.2.2 hx hz hNbr,
      rawTopNativeG0LiftedStencil432 N' step B hN' x z q.2.2 s.2.2 hx hz hNbr]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeG0GaugeWindowLocal432
