import ActualOldReverseFrozenHeldJointSource432
import ActualOldReverseHeldAffineProfileMeasurable432
import ActualOldReverseHeldTaggedMandatoryMeasurable432

/-! Actual joint frozen-Haar and Used affine/profile fields\nat same fixed original V/T/sector. Covariance fixed, mean\nmoves through literal frozen f. No independent chart. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualNativeCurvatureChord851 ActualRepairReferenceMeasurable851
  ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851 ActualNativeFaceSelectorBall851
  ActualSelectedGramWindowBinding851 ActualPredictorTrueMean851
open MeasureTheory Set
open scoped BigOperators Matrix
noncomputable section

variable {N M:ℕ+}{Seed:Type*}[Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "H"=>ActualFirstSignedChannel432

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)(hχ:Measurable χfrozen)
local notation "w" => actualOldOrdinaryNativeWindows432 N M step.L sites r tree

local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (Used:Finset Act)(unused:Act→ℝ)(y:ℝ)(hy:0<y)
local notation "Z" => Config N.val×(Used→ℝ)
local notation "Rows0" => fun p:Z=>actualOldOrdinarySelectedRowsOnPhysicalChart432 T steps row v cutC
  hnz cut sites r tree p.1 dchart cfrozen χfrozen
local notation "Held" => fun p:Z=>actualOldOrdinaryNativeHeldChart432 N M step.L V sites r tree
  (Rows0 p) Used p.1 unused y hy cutF


local notation "F" => RegisteredFace N.val
local notation "B" => RegisteredBond M.val
local notation "R" => ActualOldAllChannelInputRow432 N M

include hχ in
theorem actualOldFrozenHeldJointCoordinateMeasurable432(q:Col):
    Measurable (fun p:Z=>actualHeldCoordinate (Held p).w (Held p).rows (Real.sqrt y)⁻¹
      (actualHeldCompletion Used p.2 unused) q):=by
  have hL:∀r i,Measurable (fun p:Z=>(Rows0 p).L r i):=fun _ _=>measurable_const
  have hf:∀r,Measurable (fun p:Z=>(Rows0 p).f r):=
    actualOldFrozenSelectedRowsFMeasurable432 T steps row v cutC hnz cut sites r tree
      Prod.fst measurable_fst dchart cfrozen χfrozen hχ
  have hz:∀i:Act,Measurable (fun p:Z=>actualHeldCompletion Used p.2 unused i):=
    actualOldJointHeldCompletionMeasurable432 Used Prod.snd (fun _=>unused)
      (fun i=>(measurable_pi_apply i).comp measurable_snd) (fun _=>measurable_const)
  exact actualHeldCoordinate_measurable432 w Rows0 hL hf
    (fun p=>actualHeldCompletion Used p.2 unused) hz (Real.sqrt y)⁻¹ q

include hχ in
theorem actualOldFrozenHeldJointMeanCoordinateMeasurable432(q:Col):
    Measurable (fun p:Z=>actualHeldCoordinate (Held p).w (Held p).rows 0
      (fun _=>0) q):=by
  have hL:∀r i,Measurable (fun p:Z=>(Rows0 p).L r i):=fun _ _=>measurable_const
  have hf:∀r,Measurable (fun p:Z=>(Rows0 p).f r):=
    actualOldFrozenSelectedRowsFMeasurable432 T steps row v cutC hnz cut sites r tree
      Prod.fst measurable_fst dchart cfrozen χfrozen hχ
  exact actualHeldCoordinate_measurable432 w Rows0 hL hf (fun _ _=>0)
    (fun _=>measurable_const) 0 q

include hχ in
theorem actualOldFrozenHeldJointAffineCurrentMeasurable432(h:H)(a:XuGap.ActualSixPhysicalRows851.InputRow F B):
    Measurable (fun p:Z=>actualOldReverseHeldWeightedAffineCurrent432 (Held p) p.2 h a):=by
  unfold actualOldReverseHeldWeightedAffineCurrent432
  apply Measurable.add
  · apply Finset.measurable_sum _
    intro q _
    exact measurable_const.mul (actualOldFrozenHeldJointCoordinateMeasurable432 T steps row v cutC
      hnz cut sites r tree dchart cfrozen χfrozen hχ Used unused y hy q)
  · exact actualOldFrozenSelectedRowsFMeasurable432 T steps row v cutC hnz cut sites r tree
      Prod.fst measurable_fst dchart cfrozen χfrozen hχ (h,a)

include hχ in
theorem actualOldFrozenHeldJointAffineMeanMeasurable432(h:H)(a:XuGap.ActualSixPhysicalRows851.InputRow F B):
    Measurable (fun p:Z=>actualOldReverseHeldWeightedAffineMean432 (Held p) h a):=by
  unfold actualOldReverseHeldWeightedAffineMean432
  apply Measurable.add
  · apply Finset.measurable_sum _
    intro q _
    exact measurable_const.mul (actualOldFrozenHeldJointMeanCoordinateMeasurable432 T steps row v cutC
      hnz cut sites r tree dchart cfrozen χfrozen hχ Used unused y hy q)
  · exact actualOldFrozenSelectedRowsFMeasurable432 T steps row v cutC hnz cut sites r tree
      Prod.fst measurable_fst dchart cfrozen χfrozen hχ (h,a)

include hχ in
theorem actualOldFrozenHeldJointRadiusMeasurable432(e:Link N.val):
    Measurable (fun p:Z=>actualOldReverseHeldPhysicalLinkRadius432 (Held p) p.2 e):=by
  unfold actualOldReverseHeldPhysicalLinkRadius432
  exact Real.continuous_sqrt.measurable.comp (Finset.measurable_sum _ (fun c _=>
    (actualOldFrozenHeldJointCoordinateMeasurable432 T steps row v cutC
      hnz cut sites r tree dchart cfrozen χfrozen hχ Used unused y hy (e,c)).pow 2))

end
end Step17Source.Occupied.Marked
