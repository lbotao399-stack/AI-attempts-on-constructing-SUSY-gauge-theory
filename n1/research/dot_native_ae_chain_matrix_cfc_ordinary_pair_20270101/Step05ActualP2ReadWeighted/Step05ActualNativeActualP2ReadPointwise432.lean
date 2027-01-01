import Step05ActualNativeJointNoiseBasisPointwise432
import Step05ActualNativeSignedFineEllPointwise432
import Step05ActualNativeP2RowShell432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaPlaquette851
open XuGap.ActualNativeAdditiveAxialCurl851
open scoped Matrix BigOperators Matrix.Norms.Operator ContDiff Topology
open Filter
set_option maxHeartbeats 600000
noncomputable section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
variable (T:ActualFirstSharedProtectedSiteTable432 N M step.L step.J (I:=I))
variable {TagA TagB:Type}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local instance : Nonempty (Fin 4→Fin step.L):=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Fin 4→Fin step.L)→TagB)
variable (δF δQ Cn:ℝ)
local notation "G" => actualOldNativeRawSharedSiteGeometry432 (hNM:=hNM) T axialDecode member decode δF δQ Cn
variable (U:Config N.val)(y:Site M.val)
local notation "r" => fineCenter step.L step.hL hNM y
local notation "σ" => T.order y
local notation "Wt" => actualOrderedFrameTable r T.lift σ
local notation "A" => ActualFrameInput N.val
local notation "Ut" => actualOldPhysicalInsertedField432 U

local notation "U0" => (fun (_:Link N.val)=>(1:SU2))
local notation "V" => actualOldPhysicalInsertedField432 U0

local notation "Y" => RawTopOriginalJointTangent432 N M→ℝ
local instance actualp2readpointwiseMetric:PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local instance : DecidableEq (RawTopOriginalJointTangent432 N M):=Classical.decEq _


theorem rawTopNativeActualP2ReadPointwise432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)(ψ:Site M.val→A→(Fin 3→ℝ))
    (hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (hMember:∀e:Link M.val,∀d:Fin step.J→(Fin 4→Fin step.L),member e (decode e d)=T.member d)
    (S:ℕ)(hSite:∀i:I,(canonicalRoute (T.lift i)).length≤S)
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκmin:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))
    (cut:RawTopOrdinaryCoordinate432 N)(k:RawTopNativeJointRow432 N M)(p:RawTopOriginalJointTangent432 N M):
    let center:RawTopOrdinaryCoordinate432 N:=fun _=>(((step.L-1)/2:ℕ):ZMod N.val)
    let η:=actualOldHistUniformContourWidth432 J κmin row/4
    let d:=dist (rawTopNativeP2RowAnchor432 N M step.L cut center k) (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L p)
    let C:=rawTopNativeP2ReadMatrix432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ steps row cut hcap
    let BF:=4*Real.exp (2*η)*Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
    let BE:=4*Real.exp (2*η)*(Fintype.card HistTwo:ℝ)*actualOldUniformEllWeightedMass432 J κmin row*
      Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))
    let BN:=Real.exp (η*(S+step.L:ℝ))*(step.L+2:ℝ)*Real.sqrt (step.κ)
    Real.exp (η*d)*|C k p|≤BF+BE+BN:=by
  classical
  letI : Nonempty HistTwo:=⟨⟨{0,1},by decide⟩⟩
  intro center η d C BF BE BN
  have hη:0<η:= (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκmin row hRow (Classical.choice (inferInstance:Nonempty HistTwo)) (Classical.choice inferInstance)).1
  have hBF:0≤BF:=by unfold BF;positivity
  have hBE:0≤BE:=by
    let q0:HistTwo:=Classical.choice inferInstance
    have hmass:0≤actualOldUniformEllWeightedMass432 J κmin row:=by
      have hpos:0≤∑'z:LiftVector,Real.exp (η*(actualOrdinaryEllCoverLength432 z:ℝ))*|actualOldLiteralEllCoeff432 steps row z q0 q0|:=
        tsum_nonneg (fun _=>by positivity)
      exact hpos.trans (actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκmin row hRow q0 q0).2.2
    unfold BE
    positivity
  have hBN:0≤BN:=by unfold BN;positivity
  cases k with
  | inl k=>
    rcases k with ⟨h,e,role⟩
    cases role
    · have hRead:C (.inl (h,e,false)) p=
        Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
        curl (fun l=>rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1)) l e.2.2)
          e.1 (orderedFaceAxis e.2.1 0) (orderedFaceAxis e.2.1 1):=by
        unfold C rawTopNativeP2ReadMatrix432 rawTopNativeP2RowLinear432
        simp only [LinearMap.smul_apply,LinearMap.comp_apply,smul_eq_mul]
        unfold rawTopNativeFineLinearF432 rawTopNativeSignedLinear432 rawTopNativeJointFineLinear432
        change _=_
        simp only [LinearMap.coe_mk,AddHom.coe_mk,rawTopOrdinaryPhysicalFineTaylorF432,rawTopPhysicalFaceCoeffOne432] <;> rfl
      rw [hRead,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hp:=rawTopNativeSignedFineBasisCurlWeighted432 N M step.L hNM cut center h η hη.le p e.1 (orderedFaceAxis e.2.1 0) (orderedFaceAxis e.2.1 1) e.2.2
      unfold d rawTopNativeP2RowAnchor432
      simp only [Sum.elim_inl,Sum.elim_inr]
      refine _root_.le_trans ?_ (show BF≤BF+BE+BN by linarith)
      unfold BF
      calc
        _=Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
            (Real.exp (η*dist (nativeCenteredParent (m:=M.val) step.L (rawTopOrdinarySignedNativeSite432 N cut center h e.1))
              (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L p))*|curl (fun l=>rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1)) l e.2.2) e.1 (orderedFaceAxis e.2.1 0) (orderedFaceAxis e.2.1 1)|):=by ring
        _≤_:= (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq (by ring)
    · have hRead:C (.inl (h,e,true)) p=
        Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
        rawTopOrdinaryPhysicalFineTaylorE432 N steps row
          (rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1))) e 1:=rfl
      rw [hRead,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      have hp:=rawTopNativeSignedFineEllPointwise432 N M step.L hNM cut center h J steps hA hJ κmin hmin hκmin row hRow p e
      unfold d rawTopNativeP2RowAnchor432
      simp only [Sum.elim_inl,Sum.elim_inr]
      refine _root_.le_trans ?_ (show BE≤BF+BE+BN by linarith)
      unfold BE
      calc
        _=Real.sqrt (1/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
            (Real.exp (η*dist (nativeCenteredParent (m:=M.val) step.L (rawTopOrdinarySignedNativeSite432 N cut center h e.1))
              (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L p))*|rawTopOrdinaryPhysicalFineTaylorE432 N steps row
                (rawTopOrdinarySignedPotential432 N cut center h (rawTopOriginalJointFine432 N M (Pi.single p 1))) e 1|):=by ring
        _≤_:=(mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq (by ring)
  | inr ec=>
    rcases ec with ⟨e,c⟩
    have hRead:C (.inr (e,c)) p=Real.sqrt step.κ*
        rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c (Pi.single p 1):=rfl
    rw [hRead,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have hp:=rawTopNativeJointNoiseBasisPointwise432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos hMember S hSite η hη.le e c p
    unfold d rawTopNativeP2RowAnchor432
    simp only [Sum.elim_inl,Sum.elim_inr]
    refine _root_.le_trans ?_ (show BN≤BF+BE+BN by linarith)
    unfold BN
    calc
      _=Real.sqrt step.κ*(Real.exp (η*dist (toNativeSite e.1) (rawTopNativeJointAnchor432 (N:=N) (M:=M) step.L p))*
          |rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c (Pi.single p 1)|):=by ring
      _≤_:=(mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)).trans_eq (by ring)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualP2ReadPointwise432
