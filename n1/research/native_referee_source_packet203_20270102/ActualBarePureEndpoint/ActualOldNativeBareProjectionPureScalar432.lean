import ActualOldNativeBarePureHTColor432
import ActualOldNativePureScalarShape432
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairedGaugeFrame851
open scoped BigOperators Matrix
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1200000
variable {n:ℕ}[NeZero n]{Read:Type}

def actualOldNativeBareBlockFixedShape432(A B:Op n)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ActualOldNativeFixedCountableShape432
      (actualOldNativeBarePhysicalBlockBank432 A rad rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 B rad rm stride a) where
  shape _ _:=Equiv.refl _
  sameLift _ _ _:=rfl
  sameReads _ _ _:=rfl
  sameWeight _ _ _:=rfl

theorem actualOldNativeBareBlockPureScalar432(A:Op n)(B:ActualOldNativeFlatSpinOp432 n)
    (g:Site n→SU2)(rad:ℕ)(rm:Link n→List Read)(stride:ℕ)(a:ℝ)
    (h:∀x y s t,actualOldNativeFiberColorBlock432 (actualOldNativeBareSiteBlock432 A x y) s t=
      B (x,s) (y,t) • adMatrix (g x*(g y)⁻¹)):
    ActualOldNativePureScalarShape432
      (actualOldNativeBareBlockFixedShape432 A (actualOldNativeFlatColorLift432 B) rad rm stride a)
      (fun i=>g i.1) (fun j=>g j.1):=by
  intro i j p
  refine ⟨B i j,?_,?_⟩
  · exact h i.1 j.1 i.2 j.2
  · exact actualOldNativeFiberFlatColorBlock432 B i.1 j.1 i.2 j.2

theorem actualOldNativeBareProjectionPureScalar432(cut:NativeSite n)(g:Site n→SU2)
    (rm:Link n→List Read)(stride:ℕ)(a:ℝ):
    ∃h:ActualOldNativeFixedCountableShape432
      (actualOldNativeBareInitialCutColorProjectionBank432 cut (gaugeFrame g (fun _=>1)) rm stride a)
      (actualOldNativeBareInitialCutColorProjectionBank432 cut (fun _=>1) rm stride a),
      ActualOldNativePureScalarShape432 h (fun i=>g i.1) (fun j=>g j.1):=by
  let U:=gaugeFrame g (fun _=>1)
  let k:=actualOldNativeBareBlockLength432
  have hH:∃h:ActualOldNativeFixedCountableShape432
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut U) 1 rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutH432 cut (fun _=>1)) 1 rm stride a),
      ActualOldNativePureScalarShape432 h (fun i=>g i.1) (fun j=>g j.1):=by
    rw [actualOldNativeBareFlatHColor432]
    exact ⟨_,actualOldNativeBareBlockPureScalar432 _ _ g _ _ _ _ (actualOldNativeBarePureHColor432 cut g)⟩
  have hT:∃h:ActualOldNativeFixedCountableShape432
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut U) 2 rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut (fun _=>1)) 2 rm stride a),
      ActualOldNativePureScalarShape432 h (fun i=>g i.1) (fun j=>g j.1):=by
    rw [actualOldNativeBareFlatTColor432]
    exact ⟨_,actualOldNativeBareBlockPureScalar432 _ _ g _ _ _ _ (actualOldNativeBarePureTColor432 cut g)⟩
  have hD:∃h:ActualOldNativeFixedCountableShape432
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut U k) (2*k) rm stride a)
      (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut (fun _=>1) k) (2*k) rm stride a),
      ActualOldNativePureScalarShape432 h (fun i=>g i.1) (fun j=>g j.1):=by
    rw [actualOldNativeBareFlatCappedColor432]
    exact ⟨_,actualOldNativeBareBlockPureScalar432 _ _ g _ _ _ _ (actualOldNativeBarePureCappedColor432 cut g k)⟩
  obtain ⟨sH,pH⟩:=hH
  obtain ⟨sT,pT⟩:=hT
  obtain ⟨sD,pD⟩:=hD
  unfold actualOldNativeBareInitialCutColorProjectionBank432
  let g' : ActualOldNativeSpinSite432 n→SU2:=fun i=>g i.1
  classical
  have he(j r:ℕ):∃h:ActualOldNativeFixedCountableShape432
      (if r<k then (ActualCountableColorPath.pow
        (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut U k) (2*k) rm stride a) j).mul
        (ActualCountableColorPath.pow (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut U) 2 rm stride a) r) else ActualCountableColorPath.zero)
      (if r<k then (ActualCountableColorPath.pow
        (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutCappedPower432 cut (fun _=>1) k) (2*k) rm stride a) j).mul
        (ActualCountableColorPath.pow (actualOldNativeBarePhysicalBlockBank432 (actualOldNativeBareCutSlack432 cut (fun _=>1)) 2 rm stride a) r) else ActualCountableColorPath.zero),
      ActualOldNativePureScalarShape432 h g' g':=by
    by_cases hr:r<k
    · rw [if_pos hr,if_pos hr]
      exact ⟨_,(pD.pow j).mul (pT.pow r)⟩
    · rw [if_neg hr,if_neg hr]
      exact ⟨ActualOldNativeFixedCountableShape432.refl _,by intro i j p;exact Empty.elim p⟩
  choose hF pF using he
  exact ⟨_,((ActualOldNativePureScalarShape432.one g').add
    ((pH.mul (ActualOldNativePureScalarShape432.series (fun _=>1)
      (fun j=>ActualOldNativePureScalarShape432.series (fun r=>(signCoeff (j*k+r):ℂ)) (pF j)))).scale (1/16))).scale (1/2)⟩
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeBareProjectionPureScalar432
