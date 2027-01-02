import ActualCorrectedPostFlatLabelZeroJan02
import ActualCorrectedSymGraphShapeReadJan02
import ActualCorrectedSymContourReadJan02

/-! Actual same-label D and Log vanish at flat, not merely
their signed matrix sums. Use the tracked original corrected
symmetric shape/read squares; the generated degree banks
supply pointwise flat zeros via the actual graph channel. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Step17Source.Occupied.ActualExplicitCanonicalStationaryBankJan02
open Step17Source.Occupied.ActualExplicitCanonicalScalarBankJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Read:Type}

theorem actualExplicitIncomingFlatZeroJan02(G:ExplicitGraphState N)(s:ActualSmoothOccupiedStep)
    (cut:Paper.Lattice N)(r:ActualStationaryLink N→List Read)(a:ℝ)
    (push:actualCorrectedGraphChannelZeroRuleJan02 (N:=N)(Read:=Read)):
    actualCorrectedEveryLabelZeroJan02 (explicitIncomingBank G s (fun _=>1) cut r a):=by
  unfold explicitIncomingBank
  intro i j p
  exact actualCorrectedExplicitGraphFlatZeroJan02 G _ _ 1 a push _ _ p

theorem actualExplicitScalarPairFlatZeroJan02
    (B:ActualStationaryScalarTensor N)(u:Paper.Lattice N)(p:ScalarOccurrenceKey u):
    scalarPairValue B (fun _=>1) u p=0:=by
  unfold scalarPairValue
  apply Finset.sum_eq_zero
  intro cs _
  have h:(∏q:Fin 2,(actualStationaryPaperCurvature
      (actualOccupiedPaperTransport (fun _=>1) u (scalarOccurrence p q).route) (cs q):ℂ))=0:=by
    apply Finset.prod_eq_zero (Finset.mem_univ (0:Fin 2))
    rw [actualCorrectedPaperTransportIdentityJan02,actualCorrectedPaperCurvatureIdentityJan02]
    simp
  simp [h]

theorem actualExplicitAveragedScalarPairFlatZeroJan02
    (B:ActualStationaryScalarTensor N)(x:Paper.Lattice N)(p:AveragedScalarKey x):
    averagedScalarPairValue B (fun _=>1) x p=0:=by
  unfold averagedScalarPairValue
  rw [actualCorrectedPulledIdentityJan02,actualExplicitScalarPairFlatZeroJan02]
  simp

variable (hs:List ActualSmoothOccupiedStep)(s:ActualSmoothOccupiedStep)
variable (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(η K a:ℝ)
variable (rX rF:(Paper.Lattice N×Fin 4)→List Read)(rC:(Paper.Lattice M×Fin 4)→List Read)
variable (Gin:ActualCountableColorPath (SpinSite N) (SpinSite N) Read)
variable (Gout:ActualCountableColorPath (SpinSite M) (SpinSite M) Read)
local notation "XF"=>(fun _=>1:Paper.GaugeField N)
local notation "WF"=>(fun _=>1:Paper.GaugeField M)
local notation "rawD"=>actualCorrectedSymGraphRawExplicitJan02 hs s XF XF WF cutF cutC η K a rX rF rC Gin Gout 0
local notation "flatD"=>actualCorrectedSymGraphRawExplicitJan02 hs s XF XF WF cutF cutC η K a rX rF rC
  (Gin.scale 0) (Gout.scale 0) 0
local notation "isoG"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gin (Gin.scale 0))
local notation "isoO"=>(⟨fun _ _=>Equiv.refl _,fun _ _ _=>rfl⟩:ActualOldColorPathLiftIso432 Gout (Gout.scale 0))
local notation "isoD"=>actualCorrectedSymGraphBetweenIsoJan02 hs s XF XF XF XF WF WF
  cutF cutC η K a rX rF rC Gin (Gin.scale 0) Gout (Gout.scale 0) isoG isoO 0 0

theorem actualExplicitGroupedGraphFlatZeroJan02
    (hi:actualCorrectedEveryLabelZeroJan02 Gin)(ho:actualCorrectedEveryLabelZeroJan02 Gout):
    actualCorrectedEveryLabelZeroJan02
      (actualCorrectedSymGraphExplicitJan02 hs s XF XF WF cutF cutC η K a rX rF rC Gin Gout 0):=by
  let hGin:=actualCorrectedLabelZeroReadAgreementJan02 Gin hi
  let hGout:=actualCorrectedLabelZeroReadAgreementJan02 Gout ho
  let H:=actualCorrectedSymActualRawGraphReadJan02 hs s XF XF XF XF WF WF cutF cutC η K a
    rX rF rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    Gin (Gin.scale 0) Gout (Gout.scale 0) hGin hGout 0
  have he:H.liftIso=isoD:=by
    simpa [H,hGin,hGout,actualCorrectedLabelZeroReadAgreementJan02,
      ActualCountablePathReadAgreement432.liftIso] using
      actualCorrectedSymGraphReadLiftIsoJan02 hs s XF XF XF XF WF WF cutF cutC η K a
        rX rF rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
        Gin (Gin.scale 0) Gout (Gout.scale 0) hGin hGout 0
  intro i j p
  change rawD.coeff i j p-flatD.coeff i j (isoD.shape i j p)*
    Paper.adjoint (actualOccupiedPaperTransport WF i.1
      (canonicalRoute (fun μ=>rawD.lift i j p μ/(s.L:ℤ))))=0
  rw [actualCorrectedPaperTransportIdentityJan02,Paper.adjoint_one,mul_one,←he]
  exact sub_eq_zero.mpr (H.coefficient i j p (fun _ _=>True.intro))

local notation "rawLog"=>actualCorrectedSymContourExplicitJan02 hs s XF XF WF cutF cutC η K a rX rF rC Gin 0
local notation "flatLog"=>actualCorrectedSymContourExplicitJan02 hs s XF XF WF cutF cutC η K a rX rF rC (Gin.scale 0) 0
local notation "isoLog"=>actualCorrectedSymCompressionResolventBetweenIsoJan02 hs s XF XF XF XF WF WF cutF cutC η K a
  rX rX rF rF rC rC Gin (Gin.scale 0) isoG 0 0 0 0

theorem actualExplicitGroupedLogFlatZeroJan02
    (hi:actualCorrectedEveryLabelZeroJan02 Gin)(lo hiR:ℝ)(i:SpinCompression N M)
    (p:(rawLog.bank 0).Path i i):
    actualRootLogPathDifference rawLog flatLog (fun i=>isoLog.shape i i) lo hiR i p=0:=by
  let hGin:=actualCorrectedLabelZeroReadAgreementJan02 Gin hi
  let H:=actualCorrectedSymActualContourReadJan02 hs s XF XF XF XF WF WF cutF cutC η K a
    rX rF rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl)
    Gin (Gin.scale 0) hGin 0
  have he:H.atZero.liftIso=isoLog:=by
    simpa [H,actualCorrectedSymActualContourReadJan02,hGin,actualCorrectedLabelZeroReadAgreementJan02,
      ActualCountablePathReadAgreement432.liftIso] using
      actualCorrectedSymResolventReadLiftIsoJan02 hs s XF XF XF XF WF WF cutF cutC η K a
        rX rF rC (fun _ _=>rfl) (fun _ _=>rfl) (fun _ _=>rfl) Gin (Gin.scale 0) hGin 0 0
  unfold actualRootLogPathDifference
  rw [←he]
  exact sub_eq_zero.mpr (actualRootLogPathReadEq432 H lo hiR i p (fun _ _=>True.intro))
end
end Step17Source.Occupied.Marked
