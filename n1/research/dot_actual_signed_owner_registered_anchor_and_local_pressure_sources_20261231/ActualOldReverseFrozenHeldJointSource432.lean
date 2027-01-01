import ActualOldReverseFrozenSelectedRowsMeasurable432
import ActualOldReverseJointHeldRawPredictorMeasurable432
import ActualOldReverseRawPredictorSharedLiftGeometry432

/-! Direct original old frozen Haar × Used joint raw field, actual\nselected rows and same fixed geometry. Frame Q and H1 callbacks\nare jointly Borel on the actual one chart, not assumed a.e.\nNo independent Gaussian or covariance. -/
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

include hχ in
theorem actualOldReverseFrozenHeldRawNativeMeasurable432:
    Measurable (fun p:Z=>(Held p).rawNative p.2):=by
  have hL:∀r i,Measurable (fun p:Z=>(Rows0 p).L r i):=fun _ _=>measurable_const
  have hf:∀r,Measurable (fun p:Z=>(Rows0 p).f r):=
    actualOldFrozenSelectedRowsFMeasurable432 T steps row v cutC hnz cut sites r tree
      Prod.fst measurable_fst dchart cfrozen χfrozen hχ
  have hF:∀e i j,Measurable (fun p:Z=>fundamental (p.1 e) i j):=by
    intro e i j
    have hc:Continuous (fun u:SU2=>fundamental u i j):=by
      unfold fundamental ActualSU2HaarU01.mat
      fun_prop
    exact hc.measurable.comp ((measurable_pi_apply e).comp measurable_fst)
  exact actualOldJointHeldRawNativeMeasurable432 w Rows0 hL hf (Real.sqrt y)⁻¹
    (fun _=>actualOldOrdinaryCopiedField432 N step.L V) Prod.fst
    (actualFrozenLink sites step.L r tree) (fun _ _ _=>measurable_const) hF
    Used Prod.snd (fun _=>unused)
    (fun i=>(measurable_pi_apply i).comp measurable_snd) (fun _=>measurable_const)

theorem actualOldReverseFrozenHeldPrecisionConst432(p q:Z):
    (Held p).Q=(Held q).Q:=rfl

open ActualOldReverseRawTaggedPredictor432
variable {TagA TagB:Type*}[Fintype TagA][Nonempty TagA][Fintype TagB][Nonempty TagB]
local notation "Box"=>Fin 4→Fin step.L
local instance : Nonempty Box:=⟨fun _=>⟨0,step.hL⟩⟩
variable (axialDecode:Site M.val→TagA→I×FrameOrder)
variable (member:Link M.val→TagB→I)(decode:Link M.val→(Fin step.J→Box)→TagB)
variable (δF δQ Cn:ℝ)(hδ:δQ≤1)
local notation "G" => actualOldRawSharedLiftPredictorGeometry432 T axialDecode member decode δF δQ Cn
variable (a:Site M.val→TagA)(b:Link M.val→TagB)
variable (hUnique:∀(u:Site M.val)(U:Config N.val),rawSiteOK432 G U u→∀f:I→SU2,
      (U,f)∈rawMinRelation432 G u→f=rawRootedMin432 G U u)

include hχ hUnique in
theorem actualOldReverseFrozenHeldRawQMeasurable432:
    Measurable (fun p:Z=>actualOldReverseHeldRawQ432 G (Held p) a b hδ p.2):=
  (rawPredictorMeasurable432 G hUnique a b hδ).comp
    (actualOldReverseFrozenHeldRawNativeMeasurable432 T steps row v cutC hnz cut sites r tree
      dchart cfrozen χfrozen hχ Used unused y hy)

include hχ hUnique in
theorem actualOldReverseFrozenHeldRawLikelihoodMeasurable432(l:ActualOldReverseLikelihoodKey432 M.val):
    Measurable (fun p:Z=>actualOldReverseHeldRawLikelihood432 G (Held p) a b p.2 l):=
  (rawReverseLikelihoodMeasurable432 G hUnique a b l).comp
    (actualOldReverseFrozenHeldRawNativeMeasurable432 T steps row v cutC hnz cut sites r tree
      dchart cfrozen χfrozen hχ Used unused y hy)

end
end Step17Source.Occupied.Marked
