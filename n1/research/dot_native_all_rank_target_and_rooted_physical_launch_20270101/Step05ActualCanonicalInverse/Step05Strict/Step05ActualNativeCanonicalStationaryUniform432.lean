import Step05ActualNativeCanonicalRectangle432
import Step05ActualNativeCompletedQ0UniformReceiver432
import Step05ActualNativeX0UniformEnergy432
import Step05ActualNativeUniformInverseEnergy432
import ActualOldNativeProtectedRecordReadReachRebound432

/-! The actual canonical stationary table closes the whole augmented
quadratic mass floor uniformly in the period. The fixed constant uses
only L,J,signed channels, true couplings and the fixed rectangle;
the same physical radius and predictor supply both positivity and
the inverse price. -/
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

def rawTopNativeCanonicalStationaryBX432:ℝ:=
  3*((Fintype.card Rect:ℝ)+(1+(Fintype.card Rect:ℝ))*(Fintype.card Rect:ℝ)*((8*rawTopNativeStationaryRadius432 step:ℕ):ℝ)^2)

def rawTopNativeCanonicalStationaryFloorB432(row:ActualOrdinaryRowConstants):ℝ:=
  let η:=min (row.cdfine/(16*(Fintype.card RawTopOrdinarySignedChannel432:ℝ))) step.κ
  let K:=rawTopNativePhysicalFixedCellB432 step/η
  max ((2+4*17*(step.L:ℝ)^4*(544+2*rawTopNativeCanonicalStationaryBX432 step))*K) (4*17*(step.L:ℝ)^4)

theorem rawTopNativeCanonicalRectangleQ0Uniform432
    (a:Site M.val→Rect×FrameOrder)(b:Link M.val→D)(hδQ:δQ≤1)
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hN:2*rawTopNativeStationaryRadius432 step<N.val)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (J:ℕ)(hA:ActualHistUniformAdmission432 J steps)(hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)
    (hκold:∀s∈steps,κmin≤s.κ)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcd:0<row.cdfine)(hκ:0<step.κ):
    ∃rad:ℝ,0<rad∧
      let Q:=rawTopOriginalQ0432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ steps row cut
      Q.PosDef∧(∀p,∑i,p i^2≤rawTopNativeCanonicalStationaryFloorB432 step row*(p⬝ᵥ(Q*ᵥp)))∧
      (∀v,∑i,(Q⁻¹*ᵥv) i^2≤(rawTopNativeCanonicalStationaryFloorB432 step row)^2*∑i,v i^2):=by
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
  let B:=rawTopNativeCanonicalStationaryFloorB432 step row
  let Q:=rawTopOriginalQ0432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ steps row cut
  have hBX:0≤rawTopNativeCanonicalStationaryBX432 step:=by unfold rawTopNativeCanonicalStationaryBX432;positivity
  have hX:∀p,rawTopNativeSqEnergy432 (rawTopOriginalX0432 N M G rad step*ᵥp)≤rawTopNativeCanonicalStationaryBX432 step*rawTopNativeSqEnergy432 p:=by
    intro p
    simpa [rawTopNativeCanonicalStationaryBX432,P] using rawTopNativeX0UniformEnergy432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad ψ hψ0 hψ he hδ hsmall (8*P) hLen hParent p
  have hPos:Q.PosDef:=rawTopActualNativeQ0Positive432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ ψ hψ0 hψ he
    hδ hsmall hQpos steps row cut hcd hκ hcap (fun _ _=>rfl) hParent
  have hfloor:∀p,∑i,p i^2≤B*(p⬝ᵥ(Q*ᵥp)):=by
    intro p
    exact rawTopNativeCompletedQ0UniformReceiver432 (hNM:=hNM) T decodeA mem decodeB δF δQ Cn rad a b hδQ ψ hψ0 hψ he
      hδ hsmall hQpos (fun _ _=>rfl) hParent steps row cut hcd hκ hcap (rawTopNativeCanonicalStationaryBX432 step) hBX hX p
  have hB:0≤B:=by
    apply le_trans (by positivity:(0:ℝ)≤4*17*(step.L:ℝ)^4)
    exact le_max_right _ _
  exact ⟨rad,hr,hPos,hfloor,rawTopNativeUniformInverseEnergy432 Q ((Matrix.isUnit_iff_isUnit_det Q).mp hPos.isUnit) B hB hfloor⟩

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeCanonicalRectangleQ0Uniform432
