import Step05ActualNativeActualQ0WeightedInverse432
import Step05ActualNativeCanonicalStationaryUniform432
import Step05ActualNativeCanonicalPhysicalQuarticRadialMinimum432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
open XuGap XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeInverseShell851 XuGap.ActualResolventExponential851 XuGap.ActualPrincipalPathPower851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
noncomputable section
set_option quotPrecheck false
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance cQjointMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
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


open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualResolventExponential851 XuGap.ActualNativeInverseShell851
open scoped Topology ContDiff Matrix BigOperators

theorem rawTopNativeCanonicalRectangleQ0QuarticRadialMinimum432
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
    let P:=rawTopNativeStationaryRadius432 step
    let S:=4*P
    let K:=8*P
    let C:=rawTopNativePhysicalQ0WeightedCap432 step J κmin row S K (Fintype.card Rect)
    let E:=rawTopNativePhysicalQ0EnergyBound432 step row K (Fintype.card Rect)
    let m:=(1+E)⁻¹
    let U:=C+2
    let σ:=min (rawTopNativeL0WeightRate432 step) (actualOldHistUniformContourWidth432 J κmin row/8)
    let γ:=splitRate σ (1+C/U) ((U-m)/U)
    let KI:=U⁻¹*splitConstant σ (1+C/U) ((U-m)/U)*(3*(4*(step.L:ℝ)^4+1)*nativeShellConstant (γ/2))
    0<γ∧∃rad:ℝ,0<rad∧
      let Q:=rawTopOriginalQ0432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ steps row cut
      let a0:=rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L
      rawTopNativeRectCap432 a0 a0 (γ/2) Q⁻¹ KI∧
      Q.PosDef∧∀B:RawTopPhysicalPotential432 M.val,
        let q:=rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut
        let LL:=rawTopOriginalL0432 N M G rad step
        let f:=rawTopOriginalNativeCubicForce432 N M G rad a b hδQ steps step row cut old3 B
        let u:=Q⁻¹*ᵥf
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
  intro P' S K C E m U σ γ KI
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
  let P:=rawTopNativeStationaryRadius432 step
  have hLen:∀y i j o,((G).pairPath y i j o).length≤8*P:=by
    intro y i j o
    change (actualOrderedLiftRoute o ((T).lift j-(T).lift i)).length≤_
    rw [actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑k:Fin 4,2*P:=Finset.sum_le_sum (fun k _=>by
        have hi:=abs_le.mp (rawTopNativeStationaryRectLiftBounds432 step i k)
        have hj:=abs_le.mp (rawTopNativeStationaryRectLiftBounds432 step j k)
        have hh:|((T).lift j-(T).lift i) k|≤(2:ℤ)*P:=by
          change |rawTopNativeStationaryRectLift432 step j k-rawTopNativeStationaryRectLift432 step i k|≤_
          unfold P
          exact abs_le.mpr ⟨by linarith,by linarith⟩
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp <;> ring
  have hSite:∀i:Rect,(canonicalRoute ((T).lift i)).length≤4*P:=by
    intro i
    rw [canonicalRoute_length]
    calc
      _≤∑k:Fin 4,P:=Finset.sum_le_sum (fun k _=>by
        have hi:=rawTopNativeStationaryRectLiftBounds432 step i k
        rw [←Int.natCast_natAbs] at hi
        exact_mod_cast hi)
      _=_:=by simp <;> ring
  have h:=rawTopNativeActualQ0WeightedInverse432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ
    ψ hψ0 hψ he hδ hsmall hQpos (fun _ _=>rfl) (4*P) hSite hParent (8*P) hLen
    J steps hA hJ κmin hmin hκold row hRow hcap cut hcd hκ
  have hPos:=rawTopActualNativeQ0Positive432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ ψ hψ0 hψ he
    hδ hsmall hQpos steps row cut hcd hκ hcap (fun _ _=>rfl) hParent
  refine ⟨h.1,rad,hr,h.2,hPos,?_⟩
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
#print axioms Step17Source.Occupied.Marked.rawTopNativeCanonicalRectangleQ0QuarticRadialMinimum432
