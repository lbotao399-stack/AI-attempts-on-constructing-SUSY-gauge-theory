import B7ActualOldSelectedAffineNativeChart432
import ActualOldReverseJointHeldRawPredictorMeasurable432
import ActualOldRegisteredPhysicalMatrixContinuous432

/-! Actual original reverse frozen-Haar parameter affects the
literal frozen logarithm and selected affine offset, not the copied
L row matrix or its mask, at fixed selected physical V/T/geometry.
Joint Borel rows and exact same Gram across UF values, no
independent moving determinant or Gaussian law. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualNativeCurvatureChord851 ActualRepairReferenceMeasurable851
  ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851 ActualNativeFaceSelectorBall851
  ActualSelectedGramWindowBinding851 ActualPredictorTrueMean851
open MeasureTheory Set
open scoped BigOperators Matrix
noncomputable section

theorem actualOldFrozenSkewRadiusContinuous432:Continuous actualOldSkewRadius432:=by
  unfold actualOldSkewRadius432
  apply Real.continuous_sqrt.comp
  apply continuous_finsetSum
  intro c _
  exact (actualOldPhysicalCurvatureContinuous432 c).pow 2

theorem actualOldSmallLogMeasurable432(c:Fin 3):
    Measurable (fun u=>actualOldSmallLog432 u c):=by
  classical
  have hr:=actualOldFrozenSkewRadiusContinuous432.measurable
  have hs:Measurable (fun u:SU2=>if actualOldSkewRadius432 u=0 then 1
      else Real.arcsin (actualOldSkewRadius432 u)/actualOldSkewRadius432 u):=
    measurable_const.piecewise (measurableSet_eq_fun hr measurable_const)
      ((Real.continuous_arcsin.measurable.comp hr).div hr)
  exact hs.mul (actualOldPhysicalCurvatureContinuous432 c).measurable

theorem actualOldFrozenLogProfileMeasurable432(dchart cfrozen t:ℝ)(χ:ℝ→ℝ)
    (hχ:Measurable χ)(c:Fin 3):
    Measurable (fun u=>actualOldFrozenLogProfile432 u dchart cfrozen t χ c):=by
  classical
  have hS:MeasurableSet {u:SU2|chord u<dchart}:=
    measurableSet_lt chordContinuous.measurable measurable_const
  have hsq:Measurable (fun u:SU2=>∑d:Fin 3,(actualOldSmallLog432 u d)^2):=
    Finset.measurable_sum _ (fun d _=>(actualOldSmallLogMeasurable432 d).pow 2)
  unfold actualOldFrozenLogProfile432
  exact ((actualOldSmallLogMeasurable432 c).mul (hχ.comp (hsq.div_const _))).piecewise
    hS measurable_const

variable {N M:ℕ+}{Z Seed:Type*}[MeasurableSpace Z][Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "H"=>ActualFirstSignedChannel432

theorem actualOldRawFrozenLogVecMeasurable432(Ubar:Config N.val)(UF:Z→Config N.val)
    (hUF:Measurable UF)(dchart cfrozen t:ℝ)(χ:ℝ→ℝ)(hχ:Measurable χ)(q:Col):
    Measurable (fun z=>actualOldRawFrozenLogVec432 Ubar (UF z) dchart cfrozen t χ q):=
  (actualOldFrozenLogProfileMeasurable432 dchart cfrozen t χ hχ q.2).comp
    (((measurable_pi_apply q.1).comp hUF).mul measurable_const)

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (UF:Z→Config N.val)(hUF:Measurable UF)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)(hχ:Measurable χfrozen)
local notation "R0" => fun z=>actualOldOrdinarySelectedRowsOnPhysicalChart432 T steps row v cutC
  hnz cut sites r tree (UF z) dchart cfrozen χfrozen
local notation "w" => actualOldOrdinaryNativeWindows432 N M step.L sites r tree

theorem actualOldFrozenSelectedRowsLConstant432(z z':Z):
    (R0 z).L=(R0 z').L:=rfl

include hUF hχ in
theorem actualOldFrozenSelectedRowsFMeasurable432(a:ActualOldAllChannelInputRow432 N M):
    Measurable (fun z=>(R0 z).f a):=by
  classical
  let af:=fun z q=>actualOldRawFrozenLogVec432 (actualOldOrdinaryCopiedField432 N step.L V)
    (UF z) dchart cfrozen v.t χfrozen q
  have haf:∀q:Col,Measurable (fun z=>af z q):=fun q=>
    actualOldRawFrozenLogVecMeasurable432 _ UF hUF dchart cfrozen v.t χfrozen hχ q
  have hf:∀q:Col,Measurable (fun z=>actualOldOrdinaryFrozenVec432 N M step.L sites r tree (af z) q):=by
    intro q
    by_cases h:actualFrozenLink sites step.L r tree q.1=true
    · simpa [actualOldOrdinaryFrozenVec432,h] using haf q
    · simp [actualOldOrdinaryFrozenVec432,h]
  unfold actualOldOrdinarySelectedRowsOnPhysicalChart432 actualOldAllChannelSelectedAffineRows432
  dsimp only
  split
  · apply measurable_const.add
    apply Finset.measurable_sum _
    intro q _
    exact measurable_const.mul (hf q)
  · exact measurable_const

theorem actualOldFrozenSelectedGramConstant432(z z':Z):
    fullSelectedGram w (R0 z)=fullSelectedGram w (R0 z'):=rfl

end
end Step17Source.Occupied.Marked
