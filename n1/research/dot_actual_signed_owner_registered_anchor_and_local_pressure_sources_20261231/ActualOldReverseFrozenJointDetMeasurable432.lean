import ActualOldReverseFrozenHeldJointSource432
import ActualOldReverseOptionalDefaultHaarMeasurable432
import B7ActualOldChronologicalOneUsedOptionalDet432

/-! Literal same actual frozen-varying ordinary selected chart:
determinant coefficients read the true fixed full Gram and
same-tag flat Gram, never the moving mean/source. Only the
outer short protector moves. Long exact ordered tails are
constant in UF and Used for this fixed V, T, tree and labels.
No omitted read or separate density. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 ActualFiniteSU2OverlapU01
  ActualGeneratedSeedGeometry851 ActualGeneratedAffineMask851
  ActualSelectedGramWindowBinding851 ActualPredictorTrueMean851
  ActualPhysicalWindowResidual851 NativeSchwartz
open MeasureTheory Set
open scoped BigOperators Matrix
noncomputable section
variable {N M:ℕ+}{Seed:Type*}[Fintype Seed]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
variable {step:ActualOrdinaryHistoryStep}{hNM:N.val=step.L*M.val}
  {cutF:Paper.Lattice N}{V:Config M.val}
variable (T:ActualOldOrdinarySharedReferenceTable432 (I:=I) step hNM cutF V)
variable (steps:List ActualOrdinaryHistoryStep)(row:ActualOrdinaryRowConstants)
variable (v:ActualPhysicalRowScalars)(cutC:Paper.Lattice M)
variable (hnz:∀b:Link M.val,actualAvg (T.connector actualFirstIdentityChannel432 b)
      (fun _=>(1:ℝ)/(step.L:ℝ)^(4*step.J))≠0)
variable (cut:ℕ)(sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
variable (dchart cfrozen:ℝ)(χfrozen:ℝ→ℝ)
local notation "w" => actualOldOrdinaryNativeWindows432 N M step.L sites r tree
local notation "Act" => ActualOldOrdinaryActiveCol432 N M step.L sites r tree
variable (Used:Finset Act)
local notation "Z" => Config N.val×(Used→ℝ)
local notation "Rows0" => fun p:Z=>actualOldOrdinarySelectedRowsOnPhysicalChart432 T steps row v cutC
  hnz cut sites r tree p.1 dchart cfrozen χfrozen
variable (Flat:Matrix Col Col ℝ)
local notation "Win"=>actualOldReversePhysicalAllWindows432 (N:=N) step.L r
local notation "Label"=>ActualFirstPhysicalDeterminantLabel432 (Link N.val)

def actualOldFrozenJointDetNegativeLog432(p:Label)(z:Z):ℝ:=
  actualFirstPhysicalDeterminantNegativeLog432 (fullSelectedGram w (Rows0 z)) Flat Win Win p

theorem actualOldFrozenJointDetNegativeLogConst432(p:Label)(z z':Z):
    actualOldFrozenJointDetNegativeLog432 T steps row v cutC hnz cut sites r tree
      dchart cfrozen χfrozen Used Flat p z=
    actualOldFrozenJointDetNegativeLog432 T steps row v cutC hnz cut sites r tree
      dchart cfrozen χfrozen Used Flat p z':=rfl

/-- Exactly original short local pair vs long ordered
determinant exponent, evaluated before its one Mayer.
Flat is actual same-tree empty-seed flat Gram. -/
def actualOldFrozenJointOptionalDetExponent432
    (outer:Z→Link N.val→ℝ)(p:Label)(z:Z):ℂ:=
  let F:=actualOldFrozenJointDetNegativeLog432 T steps row v cutC hnz cut sites r tree
    dchart cfrozen χfrozen Used Flat p z
  match p with
  | .localPair e=>if outer z e=0 then 0 else -(outer z e:ℂ)*(F:ℂ)
  | _=>-(F:ℂ)

theorem actualOldFrozenJointOptionalDetMeasurable432
    (outer:Z→Link N.val→ℝ)(ho:∀e,Measurable (fun z=>outer z e))
    (p:Label):
    Measurable (actualOldFrozenJointOptionalDetExponent432 T steps row v cutC hnz cut sites r tree
      dchart cfrozen χfrozen Used Flat outer p):=by
  let z0:Z:=(fun _=>1,fun _=>0)
  have he:Measurable (fun z:Z=>
      (actualOldFrozenJointDetNegativeLog432 T steps row v cutC hnz cut sites r tree
        dchart cfrozen χfrozen Used Flat p z:ℂ)):=by
    simp_rw [actualOldFrozenJointDetNegativeLogConst432 T steps row v cutC hnz cut sites r tree
      dchart cfrozen χfrozen Used Flat p _ z0]
    exact measurable_const
  unfold actualOldFrozenJointOptionalDetExponent432
  split
  · rename_i e
    exact Measurable.ite (measurableSet_eq (ho e) measurable_const) measurable_const
      ((Complex.continuous_ofReal.measurable.comp (ho e)).neg.mul he)
  · exact he.neg

end
end Step17Source.Occupied.Marked
