import Step05ActualNativeJointGramPSD432
import Step05ActualNativeClosedCochain432

namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualRepairCompactAngle851
  XuGap.ActualFrameRowMinimizer851 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualOldReverseRawTaggedPredictor432
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948 XuGap.ActualPhysicalFlatSymbolEntry851
  XuGap.ActualRepairCompatiblePair851 XuGap.ActualRepairPathCompatibility851 XuGap.ActualNativePathJetPrice851 XuGap.ActualPredictorTrueMean851 XuGap.ActualNativeQuaternionChord851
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

def rawTopNativeIdentityChannel432:RawTopOrdinarySignedChannel432:=(Equiv.refl _,fun _=>true)

theorem rawTopNativeIdentitySignedSite432(cut center:RawTopOrdinaryCoordinate432 N)(x:Site N.val):
    rawTopOrdinarySignedNativeSite432 N cut center rawTopNativeIdentityChannel432 x=x:=by
  unfold rawTopOrdinarySignedNativeSite432 rawTopNativeIdentityChannel432
  simp only [Equiv.refl_symm,Equiv.refl_apply,if_true,rawTopOrdinaryCutCoord432]
  have he: (fun j:Fin 4=>center j+(rawTopOrdinaryNativeCoord432 N x j+cut j+1-center j)-cut j-1)=
      rawTopOrdinaryNativeCoord432 N x:=by funext j; ring
  rw [he]
  rcases x with ⟨x0,x1,x2,x3⟩
  simp [rawTopOrdinaryNativeOfCoord432,rawTopOrdinaryNativeCoord432,coord]

theorem rawTopNativeIdentitySignedPotential432(cut center:RawTopOrdinaryCoordinate432 N)(u:RawTopPhysicalPotential432 N.val):
    rawTopOrdinarySignedPotential432 N cut center rawTopNativeIdentityChannel432 u=u:=by
  funext e c
  unfold rawTopOrdinarySignedPotential432
  rw [rawTopNativeIdentitySignedSite432]
  rfl

def rawTopNativePositivePair432(j k:Fin 4)(h:j<k):HistTwo:=⟨{j,k},Finset.card_pair (ne_of_lt h)⟩

theorem rawTopNativePositivePairAxes432(j k:Fin 4)(h:j<k):
    orderedFaceAxis (rawTopNativePositivePair432 j k h) 0=j∧
    orderedFaceAxis (rawTopNativePositivePair432 j k h) 1=k:=by
  constructor
  · simp [orderedFaceAxis,rawTopNativePositivePair432,Finset.min'_pair,min_eq_left h.le]
  · simp [orderedFaceAxis,rawTopNativePositivePair432,Finset.max'_pair,max_eq_right h.le,
      show (1:Fin 2)≠0 by decide]

theorem rawTopNativeKernelCurlAndBond432(rad:ℝ)(a:Site M.val→TagA)(b:Link M.val→TagB)(hδQ:(G).δQ≤1)
    (ψ:Site M.val→A→(Fin 3→ℝ))(hψ0:∀y,ψ y 0=0)(hψ:∀y,ContDiffAt ℝ ⊤ (ψ y) 0)
    (he:∀ᶠ a in 𝓝 (0:A),∀y,rawTopOriginalCenter432 G rad (V a) y=actualFrameExpGroup (ψ y a)∧
      rawTopOriginalCenterCondition432 G rad (V a) y (rawTopOriginalCenter432 G rad (V a) y))
    (hδ:0<δF)(hsmall:δF≤actualOldNativeRawBorelUniformThreshold432)(hQpos:0<δQ)
    (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)(cut:RawTopOrdinaryCoordinate432 N)
    (hcd:0<row.cdfine)(hκ:0<step.κ)
    (hcap:∀i j:HistTwo,Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z i j|))(p:Y)
    (hzero:p⬝ᵥ((rawTopOriginalNativeJointq432 N M G rad a b hδQ steps step row cut)*ᵥp)=0):
    (∀x:Site N.val,∀i j:Fin 4,∀c:Fin 3,
      XuGap.ActualNativeAdditiveAxialCurl851.curl (fun l=>rawTopOriginalJointFine432 N M p l c) x i j=0)∧
    (∀e:Link M.val,∀c:Fin 3,rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p=0):=by
  have hr:=rawTopNativeJointqKernelReads432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ ψ hψ0 hψ he hδ hsmall hQpos
    steps row cut hcd.le hκ.le hcap p hzero
  have hH:0<(Fintype.card RawTopOrdinarySignedChannel432:ℝ):=by positivity
  have hf:∀e:RawTopNativeFineFaceColor432 N,rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOriginalJointFine432 N M p) e 1=0:=by
    intro e
    have hh:=hr (.inl (rawTopNativeIdentityChannel432,e,false))
    change Real.sqrt (row.cdfine/(Fintype.card RawTopOrdinarySignedChannel432:ℝ))*
      rawTopOrdinaryPhysicalFineTaylorF432 N (rawTopOrdinarySignedPotential432 N cut
      (fun _=>(((step.L-1)/2:ℕ):ZMod N.val)) rawTopNativeIdentityChannel432 (rawTopOriginalJointFine432 N M p)) e 1=0 at hh
    rw [rawTopNativeIdentitySignedPotential432] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Real.sqrt_pos.2 (div_pos hcd hH)).ne'
  have hpos:∀x:Site N.val,∀i j:Fin 4,∀h:i<j,∀c:Fin 3,
      XuGap.ActualNativeAdditiveAxialCurl851.curl (fun l=>rawTopOriginalJointFine432 N M p l c) x i j=0:=by
    intro x i j hij c
    have hh:=hf (x,rawTopNativePositivePair432 i j hij,c)
    rw [rawTopOrdinaryPhysicalFineTaylorF432,rawTopPhysicalFaceCoeffOne432,
      (rawTopNativePositivePairAxes432 i j hij).1,(rawTopNativePositivePairAxes432 i j hij).2] at hh
    exact hh
  refine ⟨?_,?_⟩
  · intro x i j c
    rcases lt_trichotomy i j with hij|hij|hij
    · exact hpos x i j hij c
    · subst j
      simp [XuGap.ActualNativeAdditiveAxialCurl851.curl]
    · have hh:=hpos x j i hij c
      unfold XuGap.ActualNativeAdditiveAxialCurl851.curl at hh ⊢
      linarith
  · intro e c
    have hh:=hr (.inr (e,c))
    change Real.sqrt step.κ*rawTopNativeJointBondLinear432 (hNM:=hNM) T axialDecode member decode δF δQ Cn rad a b hδQ e c p=0 at hh
    exact (mul_eq_zero.mp hh).resolve_left (Real.sqrt_pos.2 hκ).ne'

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeKernelCurlAndBond432
