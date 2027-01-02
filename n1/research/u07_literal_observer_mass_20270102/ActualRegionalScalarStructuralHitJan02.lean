import ActualIntrinsicRegionStoredQueryRosterJan02
import ActualAssignedScalarPairReplayJan02

/-! Exact structural pruning of a closed regional scalar path.
No numerical-zero predicate is used. Both the full original R and
J complete reads (including the explicit J appended direct list)
are used. Fresh stage support restriction, not a replacement of
an already fixed graph. Source-only; no native replay. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open Step17Source.Occupied.ExplicitSelectedScalarRootRebindJan02
open Step17Source.Occupied.ExplicitStationaryMeasuredChronologyJan02
open XuGap XuGap.ActualFiniteSU2OverlapU01
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local notation "Read"=>ActualOldPhysicalRead432 N.val M.val
local notation "Stored"=>ActualMidStoredLink432 N
local notation "PS"=>Paper.ActualAuthorGeneratedExteriorRead432.Slot M
variable (regionCutF:Paper.Lattice N)
variable (B:ActualStationaryScalarTensor N)
variable (keepR:Finset (ScalarRootKey N))(keepJ:Finset (UnitRootKey N))
variable (a:ℝ)(gaugeHs:List ActualOrdinaryHistoryStep)(σ:ℝ)
variable (s:ActualSmoothOccupiedStep)(cutF:Paper.Lattice N)(cutC:Paper.Lattice M)
variable {q:ℕ}(F Vstar:Paper.GaugeField N)(regionOf:Stored→Option (Fin q))
local notation "RP"=>regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC F Vstar regionOf
local notation "es" i k p=>actualIntrinsicRegionalScalarStoredQueriesJan02 regionCutF B keepR keepJ a gaugeHs σ s cutF cutC F Vstar regionOf i k p
local notation "Q0"=>actualIntrinsicStoredQueryOnlyJan02 (M:=M) regionCutF
local notation "R0"=>(fun (_:Stored)=>[]:Stored→List Read)
local notation "dec"=>actualIntrinsicStoredQueryDecodeJan02 (M:=M) regionCutF
local notation "c"=>(fun _=>(((s.L-1)/2:ℕ):ZMod N.val))
local notation "u" stage=>fun e:ActualStationaryLink N=>actualHybridMidField432 F Vstar regionOf stage (e.1+c,e.2)
local notation "r0" stage=>fun e:ActualStationaryLink N=>actualOldHybridSignReadMap432 R0 R0 Q0 regionOf stage (e.1+c,e.2)

def actualRegionalScalarStructuralHitJan02(i k:PS)(p:RP.Path i k):Prop:=
  ∃e∈es i k p,regionOf e=some p.1

theorem actualRegionalScalarNoHitZeroJan02(i k:PS)(p:RP.Path i k)
    (h:¬actualRegionalScalarStructuralHitJan02 regionCutF B keepR keepJ a gaugeHs σ s cutF cutC F Vstar regionOf i k p):
    RP.coef i k p=0:=by
  classical
  let agree:Read→Prop:=fun b=>∀e,dec b=some e→regionOf e≠some p.1
  have hread:∀b∈regionalClosedScalarReads B keepR keepJ a gaugeHs σ s cutF cutC F Vstar regionOf R0 R0 Q0 i k p,agree b:=by
    intro b hb e he hreg
    apply h
    refine ⟨e,?_,hreg⟩
    unfold actualIntrinsicRegionalScalarStoredQueriesJan02
    exact List.mem_filterMap.mpr ⟨b,hb,he⟩
  have hfield:∀e,(∀b∈r0 p.1.val e,agree b)→u p.1.val e=u (p.1.val+1) e:=by
    intro e he
    apply Eq.symm
    apply actualHybridMidField_successive_eq432
    let e':Stored:=(e.1+c,e.2)
    have hr:∀b∈Q0 e',agree b:=by
      intro b hb
      apply he b
      unfold actualOldHybridSignReadMap432
      exact List.mem_append.mpr (Or.inl hb)
    let b:Read:=.raw ((siteEquiv N regionCutF).symm e'.1,e'.2)
    exact hr b (by simp [b,actualIntrinsicStoredQueryOnlyJan02]) e'
      (by simp [b,actualIntrinsicStoredQueryDecodeJan02])
  unfold regionalClosedScalarReads regionalFineReads at hread
  unfold regionalClosedScalarBank regionalParentDifference explicitScalarParentBank regionalFineDifference
  apply sub_eq_zero.mpr
  exact actualExplicitIScalarCoeffReplayJan02
    (agree:=agree) (u p.1.val) (u (p.1.val+1)) (r0 p.1.val) hfield
    B keepR keepJ cutF 1 a gaugeHs σ _ _ p.2.2
    (fun b hb=>hread b (List.mem_append.mpr (Or.inl hb)))

/-- The fixed original R/J parent and both endpoint query shadows
do not evaluate F/Vstar. The scalar coefficients themselves
generally differ on different charts; only this structural
membership is transported. The parent path type is independent
of the numerical fields by its explicit dependent constructors. -/
theorem actualRegionalScalarStructuralQueriesFieldIndependentJan02
    (F' Vstar':Paper.GaugeField N)(i k:PS)(p:RP.Path i k):
    actualIntrinsicRegionalScalarStoredQueriesJan02 regionCutF B keepR keepJ a gaugeHs σ
      s cutF cutC F Vstar regionOf i k p=
    actualIntrinsicRegionalScalarStoredQueriesJan02 regionCutF B keepR keepJ a gaugeHs σ
      s cutF cutC F' Vstar' regionOf i k p:=by
  rcases p with ⟨j,u,v⟩
  cases v <;> rfl

theorem actualRegionalScalarStructuralHitFieldIndependentJan02
    (F' Vstar':Paper.GaugeField N)(i k:PS)(p:RP.Path i k):
    actualRegionalScalarStructuralHitJan02 regionCutF B keepR keepJ a gaugeHs σ
      s cutF cutC F Vstar regionOf i k p↔
    actualRegionalScalarStructuralHitJan02 regionCutF B keepR keepJ a gaugeHs σ
      s cutF cutC F' Vstar' regionOf i k p:=by
  unfold actualRegionalScalarStructuralHitJan02
  rw [actualRegionalScalarStructuralQueriesFieldIndependentJan02 regionCutF B keepR keepJ a gaugeHs σ
    s cutF cutC F Vstar regionOf F' Vstar' i k p]

/-- No-hit at the structural master implies actual exact zero
at the physical local numerical chart. No assumption that the
master's inert field values equal the numerical chart. -/
theorem actualRegionalScalarMasterNoHitActualZeroJan02
    (F' Vstar':Paper.GaugeField N)(i k:PS)(p:RP.Path i k)
    (h:¬actualRegionalScalarStructuralHitJan02 regionCutF B keepR keepJ a gaugeHs σ
      s cutF cutC F Vstar regionOf i k p):
    (regionalClosedScalarBank B keepR keepJ a gaugeHs σ s cutF cutC F' Vstar' regionOf).coef i k p=0:=
  actualRegionalScalarNoHitZeroJan02 regionCutF B keepR keepJ a gaugeHs σ
    s cutF cutC F' Vstar' regionOf i k p
    (fun h'=>h ((actualRegionalScalarStructuralHitFieldIndependentJan02 regionCutF B keepR keepJ a gaugeHs σ
      s cutF cutC F Vstar regionOf F' Vstar' i k p).mpr h'))

end
end Step17Source.Occupied.Marked
