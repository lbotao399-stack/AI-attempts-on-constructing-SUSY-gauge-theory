import Step05ActualNativeCanonicalQ0AndActualNormal432
import Step05ActualNativeActualA0PhysicalQuarticMinimum432
import Step05ActualNativeActualFullQuarticRadial432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option quotPrecheck false
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _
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


open scoped Topology ContDiff Matrix BigOperators

theorem rawTopNativeCanonicalRectanglePhysicalQuarticRadialMinimum432
    (a:Site M.val→Rect×FrameOrder)(b:Link M.val→D)(hδQ:δQ≤1)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hN:2*rawTopNativeStationaryRadius432 step<N.val)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκold:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hL:∀s∈steps,1<s.L)(hOdd:∀s∈steps,s.L%2=1)(hκhist:∀s∈steps,0<s.κ)
    (hL':3≤step.L)(hOdd':step.L%2=1)(hK:4≤step.J)(hJK:step.J≤J)(hKJ:J≤step.J+1)(hκs:κmin≤step.κ)
    (old3:RawTopDirectC3Bank432)(old4:RawTopDirectC4Bank432)
    (u0:ℝ)(hu0:0<u0)(hOld3:rawTopActualC3PriorWeighted432 old3 u0)(hOld4:rawTopActualC4PriorWeighted432 old4 u0):
    ∃rad:ℝ,0<rad∧
      let Q0:=rawTopOriginalQ0432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ steps row cut
      let q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
      let LL:=rawTopOriginalL0432 N M G rad step
      Q0.PosDef∧∀B:RawTopPhysicalPotential432 M.val,
        let f:=rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B
        let u:=Q0⁻¹*ᵥf
        let v:=rawTopOriginalNativeStationaryTangent432 N M steps step B
        let P4:=rawTopOriginalNativeJointP4_432 N M G rad a b hδQ steps step row cut old3 old4 v B
        let C4:=rawTopOriginalNativeOutputQuartic432 N M G rad a b hδQ steps step row cut old3 old4 B
        let fine:=rawTopOriginalJointFine432 N M v
        let p:=rawTopNativeJointStrike432 (N:=N) (M:=M) fine (rawTopOriginalJointFrame432 N M v) B
        let F:=rawTopNativeJointFineNoiseAction432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ steps row cut
        let f0:=fun s:ℝ=>F (s•p)
        let g0:=rawTopActualSignedPriorValue432 N (rawTopActualC3PriorValue432 N old3) cut 0 fine
        let h0:=rawTopActualSignedPriorValue432 N (rawTopActualC4PriorValue432 N old4) cut 0 fine
        (ContDiffAt ℝ 4 (f0+g0+h0) 0∧rawTopNormalizedTaylor432 (f0+g0+h0) 4=P4)∧
        LL*ᵥu=0∧q*ᵥu=f∧∀δ:RawTopOriginalJointTangent432 N M→ℝ,
          P4+(1/2)*(δ⬝ᵥ(q*ᵥδ))+f⬝ᵥδ=
            C4+(1/2)*((δ+u)⬝ᵥ(q*ᵥ(δ+u)))∧
          C4≤P4+(1/2)*(δ⬝ᵥ(q*ᵥδ))+f⬝ᵥδ∧
          (P4+(1/2)*(δ⬝ᵥ(q*ᵥδ))+f⬝ᵥδ=C4↔
            ∃g:RawTopOriginalGaugeSite432 N→ℝ,rawTopOriginalRtot432 N M G*ᵥg=δ+u):=by
  classical
  have hP:step.L≤rawTopNativeStationaryRadius432 step:=by
    unfold rawTopNativeStationaryRadius432
    have hh:=Nat.mul_le_mul_right step.L (show 2≤step.J+3 by omega)
    have :=step.hL
    omega
  have hParent:=rawTopNativeRectangleParentMember432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn
    (rawTopNativeStationaryRadius432 step) hP hN (rawTopNativeStationaryRectLiftBounds432 step) (rawTopNativeStationaryRectLiftInj432 step)
    (fun z hz=>⟨rawTopNativeStationaryRectMember432 step z hz,rawTopNativeStationaryRectMemberLift432 step z hz⟩)
  obtain ⟨rad,hr,ψ,hψ0,hψ,he⟩:=actualOldNativeRawCenterFlatAllSitesCondition432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn hδ hsmall
  have hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|):=by
    intro i j
    obtain ⟨hη,hs,_⟩:=actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκold row hRow i j
    apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ hs
    intro z
    change |actualOldLiteralEllCoeff432 steps row z i j|≤_
    exact le_mul_of_one_le_left (abs_nonneg _) (Real.one_le_exp (by positivity))
  have hPos:=rawTopActualNativeQ0Positive432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ ψ hψ0 hψ he
    hδ hsmall hQpos steps row cut hcd hκ hcap (fun _ _=>rfl) hParent
  refine ⟨rad,hr,hPos,?_⟩
  intro B
  have hAbs:∀f c,Summable (fun z:Fin 2→LiftVector=>|old3 z f c|):=by
    intro f c
    apply Summable.of_nonneg_of_le (fun _=>abs_nonneg _) _ (hOld3 (f,c))
    intro z
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
  refine ⟨?_,?_⟩
  · exact rawTopNativeActualFullQuarticRadial432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ ψ hψ
      (he.mono fun _ h y=>(h y).1) hδ hsmall hQpos J steps hA hJ κmin hmin hκold row hRow cut old3 old4 u0 hu0 hOld3 hOld4
      (rawTopOriginalNativeStationaryTangent432 N M steps step B) B
  · exact rawTopNativeActualA0PhysicalQuarticMinimum432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
      steps row cut hcd hκ hcap (fun _ _=>rfl) hParent J hA hJ κmin hmin hκold hRow hL hOdd hκhist hL' hOdd' hK hJK hKJ hκs old3 hAbs old4 B
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCanonicalRectanglePhysicalQuarticRadialMinimum432
