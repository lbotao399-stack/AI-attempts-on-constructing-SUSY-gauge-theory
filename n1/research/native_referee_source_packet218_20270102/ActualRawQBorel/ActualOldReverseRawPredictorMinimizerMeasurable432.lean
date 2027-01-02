import ActualOldNativeRawTaggedPredictorCore432
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic.FunProp
import OriginalActualPredictorTrueMean851

/-! Borel source of the literal old, moving tagged MINIMIZER.
No measurability of Classical.choose on the bad branch is
required. Use compact projection of the actual closed
minimum relation on the complete finite pair objective;
uniqueness is only the original strict-success receipt.
Source-only. -/
namespace XuGap.ActualOldReverseRawTaggedPredictor432
open ActualFiniteSU2OverlapU01 ActualU1GaugeAdmissionU01
  ActualNativeCurvatureChord851 ActualNativeSignedRootedPredictor851
  ActualNativeSignedPathStokes948 ActualFrameRowMinimizer851
  ActualU1AdjointAlgebraU01
open Set MeasureTheory
open scoped BigOperators
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n m:ℕ}[NeZero n][NeZero m]
variable {Patch Order TagA TagB Box Edge Face:Type}
 [Fintype Patch][Fintype Order][Nonempty Order][Fintype TagA][Nonempty TagA]
 [Fintype TagB][Nonempty TagB][Fintype Box][Nonempty Box][Fintype Edge][Fintype Face]
variable {JN:ℕ}
variable (G:RawPredictorGeometry (n:=n) (m:=m) (Patch:=Patch) (Order:=Order)
  (TagA:=TagA) (TagB:=TagB) (Box:=Box) (Edge:=Edge) (Face:=Face) JN)

theorem rawChordContinuous432:Continuous chord:=by
  unfold chord traceReal Matrix.trace fundamental ActualSU2HaarU01.mat
  fun_prop

theorem rawSignedTransportContinuous432 (x:Site n)(p:List Step):
    Continuous (fun U:Config n=>signedTransport U x p):=by
  induction p generalizing x with
  | nil=>exact continuous_const
  | cons s p ih=>
    change Continuous (fun U:Config n=>stepUnit U x s*signedTransport U (stepEnd x s) p)
    apply Continuous.mul _ (ih _)
    cases s with
    | inl μ=>exact continuous_apply (x,μ)
    | inr μ=>exact (continuous_apply (retreat x μ,μ)).inv

theorem rawPairContinuous432(y:Site m)(i j:Patch)(o:Order):
    Continuous (fun U:Config n=>rawPair432 G U y i j o):=
  rawSignedTransportContinuous432 _ _

theorem rawRootContinuous432(y:Site m)(i:Patch)(o:Order):
    Continuous (fun U:Config n=>rawRoot432 G U y i o):=
  rawSignedTransportContinuous432 _ _

theorem rawAxialContinuous432(y:Site m)(a:TagA)(i:Patch):
    Continuous (fun U:Config n=>rawAxial432 G U y a i):=by
  unfold rawAxial432
  exact (rawSignedTransportContinuous432 _ _).inv.mul
    (rawSignedTransportContinuous432 _ _)

theorem rawSiteOKOpen432(y:Site m):
    IsOpen {U:Config n|rawSiteOK432 G U y}:=by
  have hs:{U:Config n|rawSiteOK432 G U y}=
    ⋂ i:Patch,⋂ j:Patch,⋂ o:Order,⋂ σ:Order,
      {U:Config n|chord (rawRoot432 G U y i σ * rawPair432 G U y i j o *
        (rawRoot432 G U y j σ)⁻¹)<G.δF}:=by ext U; simp [rawSiteOK432]
  rw [hs]
  apply isOpen_iInter_of_finite;intro i
  apply isOpen_iInter_of_finite;intro j
  apply isOpen_iInter_of_finite;intro o
  apply isOpen_iInter_of_finite;intro σ
  exact isOpen_lt (rawChordContinuous432.comp
    (((rawRootContinuous432 G y i σ).mul (rawPairContinuous432 G y i j o)).mul
      (rawRootContinuous432 G y j σ).inv)) continuous_const

theorem rawTotalJointContinuous432(y:Site m):
    Continuous (fun v:Config n×(Patch→SU2)=>
      totalCost (rawPair432 G v.1 y) (actualOldUniformReference432 Order) v.2):=by
  unfold totalCost pairCost
  apply continuous_finsetSum;intro i _
  apply continuous_finsetSum;intro j _
  apply continuous_finsetSum;intro o _
  apply continuous_const.mul
  apply Continuous.pow
  apply rawChordContinuous432.comp
  exact (((continuous_apply i).comp continuous_snd).mul
    ((rawPairContinuous432 G y i j o).comp continuous_fst)).mul
      (((continuous_apply j).comp continuous_snd).inv)

theorem rawTotalFixedContinuous432(y:Site m)(g:Patch→SU2):
    Continuous (fun v:Config n×(Patch→SU2)=>
      totalCost (rawPair432 G v.1 y) (actualOldUniformReference432 Order) g):=by
  unfold totalCost pairCost
  apply continuous_finsetSum;intro i _
  apply continuous_finsetSum;intro j _
  apply continuous_finsetSum;intro o _
  apply continuous_const.mul
  apply Continuous.pow
  apply rawChordContinuous432.comp
  exact (continuous_const.mul ((rawPairContinuous432 G y i j o).comp continuous_fst)).mul
    continuous_const

def rawMinRelation432(y:Site m):Set (Config n×(Patch→SU2)):=
  {v|v.2 (G.root y)=1 ∧
    ∀g:Patch→SU2,totalCost (rawPair432 G v.1 y) (actualOldUniformReference432 Order) v.2≤
      totalCost (rawPair432 G v.1 y) (actualOldUniformReference432 Order) g}

theorem rawMinRelationClosed432(y:Site m):
    IsClosed (rawMinRelation432 G y):=by
  have hs:rawMinRelation432 G y=
    {v:Config n×(Patch→SU2)|v.2 (G.root y)=1} ∩
      (⋂g:Patch→SU2,{v:Config n×(Patch→SU2)|
        totalCost (rawPair432 G v.1 y) (actualOldUniformReference432 Order) v.2≤
        totalCost (rawPair432 G v.1 y) (actualOldUniformReference432 Order) g}):=by
    ext v; simp [rawMinRelation432]
  rw [hs]
  apply IsClosed.inter
  · exact isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const
  · apply isClosed_iInter;intro g
    exact isClosed_le (rawTotalJointContinuous432 G y)
      (rawTotalFixedContinuous432 G y g)

/-- Projection of actual global rooted minimizers whose
i-coordinate belongs to C is closed, even at a bad input
where several rooted minimizers may exist. -/
theorem rawMinProjectionClosed432(y:Site m)(i:Patch)(C:Set SU2)(hc:IsClosed C):
    IsClosed (Prod.fst '' ((rawMinRelation432 G y) ∩
      {v:Config n×(Patch→SU2)|v.2 i∈C})):=by
  apply isClosedMap_fst_of_compactSpace
  exact (rawMinRelationClosed432 G y).inter
    (hc.preimage ((continuous_apply i).comp continuous_snd))

theorem rawSelectedFrameMeasurable432(a:Site m→TagA)(y:Site m)(i:Patch)
    (hUnique:∀U:Config n,rawSiteOK432 G U y→∀f:Patch→SU2,
      (U,f)∈rawMinRelation432 G y→f=rawRootedMin432 G U y):
    Measurable (fun U:Config n=>rawSelectedFrame432 G U a y i):=by
  classical
  apply measurable_of_isClosed
  intro C hc
  let S:={U:Config n|rawSiteOK432 G U y}
  let P:=Prod.fst '' (rawMinRelation432 G y ∩ {v:Config n×(Patch→SU2)|v.2 i∈C})
  have hs:MeasurableSet S:=(rawSiteOKOpen432 G y).measurableSet
  have hp:MeasurableSet P:=(rawMinProjectionClosed432 G y i C hc).measurableSet
  have he:(fun U:Config n=>rawSelectedFrame432 G U a y i) ⁻¹' C=
    (S∩P)∪(Sᶜ ∩ (fun U:Config n=>rawAxial432 G U y (a y) i) ⁻¹' C):=by
    ext U
    by_cases hok:rawSiteOK432 G U y
    · have hP:U∈P↔rawRootedMin432 G U y i∈C:=by
        constructor
        · rintro ⟨⟨U',f⟩,⟨hf,hc'⟩,rfl⟩
          rw [←hUnique U' hok f hf]
          exact hc'
        · intro hm
          exact ⟨(U,rawRootedMin432 G U y),
            ⟨⟨rawRootedMinRoot432 G U y,rawRootedMinCost432 G U y⟩,hm⟩,rfl⟩
      simp [rawSelectedFrame432,hok,S,hP]
    · simp [rawSelectedFrame432,hok,S]
  rw [he]
  exact (hs.inter hp).union (hs.compl.inter
    ((rawAxialContinuous432 G y (a y) i).measurable hc.measurableSet))

end
end XuGap.ActualOldReverseRawTaggedPredictor432

#print axioms XuGap.ActualOldReverseRawTaggedPredictor432.rawSelectedFrameMeasurable432
