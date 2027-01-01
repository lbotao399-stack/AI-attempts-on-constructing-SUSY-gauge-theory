import ActualOldReverseUniformLocalRepairRecordBound432

/-! Literal original reverse complete retained record
constructor. The outer raw sample IS the whole physical
uniform reference tag tuple and all frozen UF Haar links.
A genuine registered local one-used callback is lifted only
by projection to its declared query sets; the exact
complete read relation, uniform bond query and zero-density
placeholder Q query are constructed, not additional
free receipts. No physical predictor Q=1 assertion.
Source-only. -/
namespace XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap
open MeasureTheory
open scoped BigOperators
open XuGap.ActualFiniteSU2OverlapU01 (SU2 Site Link Config gaugeHaar)
open XuGap.ActualStationaryCompleteRawRead944
open XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualRepairInstructionJoint948
open XuGap.ActualRepairInstructionCycleWeight948
noncomputable section

variable {n m:ℕ}{S:Type*}{A B T I J:Type*}
  [Fintype A][Nonempty A][Fintype B][Nonempty B][Fintype T]
  [Fintype I][Fintype J]
abbrev ActualOldReverseWholeRawSample432(m:ℕ)(A B T I J:Type*):Type*:=
  OriginalWholeTag944 m A B (Site m→T)×((I⊕J)→SU2)

/-- The full sample is kept intact (including unused
coordinates). Its observer admissibility is exactly actual
finite tag-by-tag integrability over frozen Haar. No new
reference measure or physical sample law. -/
def actualOldReverseFullRawReference432
    (U:S→Config n)(treeW:Site m→T→ℝ)
    (treeUnit:∀s,∑t:T,treeW s t=1):
    CompleteRawStep (n:=n) (m:=m) (A:=A) (B:=B) (T:=Site m→T)
      (K:=I⊕J) S (ActualOldReverseWholeRawSample432 m A B T I J) 0:=
  actualOldReverseUniformOuterRawStep432 U treeW treeUnit
    (fun _ tag V=>(tag,V))
    (fun F=>∀tag,Integrable (fun V:(I⊕J)→SU2=>F (tag,V))
      (Measure.pi fun _ :(I⊕J)=>gaugeHaar))
    (fun _ F hF tag=>hF tag)

variable {C Aux G X:Type*}[Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
  [Fintype G][Fintype X]
variable {p:Site m→Prop}{r:Link m→Prop}{q:Site m→Prop}
  [DecidablePred p][DecidablePred r][DecidablePred q]

/-- Literal restriction of complete original physical outer
sample to the actually declared query keys of the component.
The auxiliary sample remains complete. The localF source
must already be the true one-used coefficient with B/R0,
likelihood, physical beta and correct full read closure. -/
def actualOldReverseLocalObserverLift432 (len:C→ℕ)
    (localF:({s:Site m//p s}→A)→({e:Link m//r e}→B)→
      ({s:Site m//q s}→T)→(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len):
    ActualOldReverseWholeRawSample432 m A B T I J→
      AuxObserver (Aux:=Aux)(G:=G)(X:=X) len :=
  fun ω=>localF (fun s=>ω.1.1 s) (fun e=>ω.1.2.1 e)
    (fun s=>ω.1.2.2 s) (ω.2∘Sum.inl)

/-- Construct exact actual retained local record. Its Q
query is the constant placeholder of the Haar container,
NOT physical predictor; physical Q and moving U likelihood
are already in localF. All physical dependencies of localF
must have been registered. Actual full raw measurability/
integrability is required on the true complete sample. -/
def actualOldReverseCompleteLocalRecord432
    (U:S→Config n)(treeW:Site m→T→ℝ)
    (treeUnit:∀s,∑t:T,treeW s t=1)(x:S)(len:C→ℕ)
    (localF:({s:Site m//p s}→A)→({e:Link m//r e}→B)→
      ({s:Site m//q s}→T)→(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (hInt:∀tag:OriginalWholeTag944 m A B (Site m→T),
      Integrable (fun V:(I⊕J)→SU2=>
        repairAuxRead len (actualOldReverseLocalObserverLift432 len localF (tag,V)))
        (Measure.pi fun _ :(I⊕J)=>gaugeHaar)):
    RepairTreeRecord (Aux:=Aux) (G:=G) (X:=X)
      (actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)) x p r q len where
  treeW:=treeW
  treeUnit:=treeUnit
  treeLaw:=fun _ _ _=>rfl
  bLocal:=fun _ _ b=>actualOldUniformReference432 B b
  bQuery:=fun _ _ _=>rfl
  qLocal:=fun _ _ _ _=>1
  qQuery:=fun _=>rfl
  F:=actualOldReverseLocalObserverLift432 len localF
  admitted:=hInt
  localF:=localF
  readQuery:=fun _ _ _ _ _ _=>rfl

/-- The exact same local callback is retained by the
record constructor. No further density or support
change after proof of actual read registration. -/
theorem actualOldReverseCompleteLocalRecord_read432
    (U:S→Config n)(treeW:Site m→T→ℝ)
    (treeUnit:∀s,∑t:T,treeW s t=1)(x:S)(len:C→ℕ)
    (localF:({s:Site m//p s}→A)→({e:Link m//r e}→B)→
      ({s:Site m//q s}→T)→(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (hInt:∀tag:OriginalWholeTag944 m A B (Site m→T),
      Integrable (fun V:(I⊕J)→SU2=>
        repairAuxRead len (actualOldReverseLocalObserverLift432 len localF (tag,V)))
        (Measure.pi fun _ :(I⊕J)=>gaugeHaar))
    (i:{s:Site m//p s}→A)(j:{e:Link m//r e}→B)(k:{s:Site m//q s}→T)(V:I→SU2):
    (actualOldReverseCompleteLocalRecord432 U treeW treeUnit x len localF hInt).localF i j k V=
      localF i j k V:=rfl


/-- The actual local complete repair observer's measurable
frozen read, with genuine local auxiliary integrability and
bounded actual coefficient, supplies full frozen-Haar
integrability. Omitted raw coordinates are merely projection
coordinates of one complete sample; they do not define a
new independent observer. -/
theorem actualOldReverseCompleteLocalObserverIntegrable432 [Nonempty G]
    (len:C→ℕ)(hl:∀c,cycleTotal (len c)≠0)
    (localF:({s:Site m//p s}→A)→({e:Link m//r e}→B)→
      ({s:Site m//q s}→T)→(I→SU2)→AuxObserver (Aux:=Aux)(G:=G)(X:=X) len)
    (hF:∀i j k V,AuxIntegrable len (localF i j k V))
    (hMeas:∀i j k,Measurable (fun V:I→SU2=>repairAuxRead len (localF i j k V)))
    (M:ℝ)(hM:0≤M)
    (hB:∀i j k V c a g t,‖localF i j k V c a g t‖≤M)
    (tag:OriginalWholeTag944 m A B (Site m→T)):
    Integrable (fun V:(I⊕J)→SU2=>
      repairAuxRead len (actualOldReverseLocalObserverLift432 len localF (tag,V)))
      (Measure.pi fun _ :(I⊕J)=>gaugeHaar):=by
  have hproj:Measurable (fun V:(I⊕J)→SU2=>V∘Sum.inl):=by
    apply measurable_pi_lambda
    intro i
    exact measurable_pi_apply (Sum.inl i)
  have hm:Measurable (fun V:(I⊕J)→SU2=>
      repairAuxRead len (actualOldReverseLocalObserverLift432 len localF (tag,V))):=
    (hMeas (fun s=>tag.1 s) (fun e=>tag.2.1 e) (fun s=>tag.2.2 s)).comp hproj
  refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro V
  exact actualRepairAuxNormBound432 len hl _ (hF _ _ _ _) M hM (hB _ _ _ _)


end
end XuGap.ActualCompleteRepairTreeLiftSeamSource
