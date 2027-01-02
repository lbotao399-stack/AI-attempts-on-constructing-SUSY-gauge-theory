import ActualIntrinsicOriginalLocalAuxReadJan02
import ActualOldNativeCompleteRepairAuxPositive432
import Mathlib.MeasureTheory.Integral.Prod

/-! Direct admission of the one-Option local coefficient in
the actual original nested reference. The physical input
is a jointly Borel coefficient read and a finite same-stage
bound, not a new auxiliary law. All priority sections are
integrable, including frames of Haar measure zero. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualCompleteRepairTreeLiftSeamSource
open XuGap.ActualRepairInstructionJoint948 XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualStationaryCompleteRawRead944 XuGap.ActualStationaryCompleteRepairSigned944
open XuGap.ActualStationaryCompleteRepairRead944
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualSU2HaarU01 (haar)
open XuGap.ActualExteriorCoefficientRead851
open MeasureTheory
open scoped BigOperators
noncomputable section
variable {n m:ℕ}{S A B T I J C Aux G X Label Out:Type*}
 [Fintype A][Nonempty A][Fintype B][Nonempty B][Fintype T]
 [Fintype I][Fintype J][Fintype C][DecidableEq C][Fintype Aux][DecidableEq Aux]
 [Fintype G][Nonempty G][Fintype X][Fintype Out][LinearOrder Out]
variable (U:S→Config n)(treeW:Site m→T→ℝ)(treeUnit:∀s,∑t:T,treeW s t=1)
variable (len:C→ℕ)
local notation "Sample"=>ActualOldReverseWholeRawSample432 m A B T I J
local notation "Tag"=>OriginalWholeTag944 m A B (Site m→T)
local notation "Frozen"=>((I⊕J)→SU2)
local notation "Frame"=>(X→SU2)
local notation "Priority"=>(X→ℝ)
local notation "μF"=>(Measure.pi fun _ : (I⊕J)=>gaugeHaar)
local notation "μG"=>(Measure.pi fun _ : X=>haar)
local notation "μP"=>(Measure.pi fun _ : X=>priorities)
local notation "Ext"=>CoeffExt (Out:=Out)
variable (compile:Label→Sample→Colours len→(Aux→G)→Frame→Priority→Option Ext)
variable (l:Label)(o:Finset Out)

def actualIntrinsicOptionObserverJan02(s:Sample):AuxObserver (Aux:=Aux) (G:=G) (X:=X) len:=
  fun c a g p=>match compile l s c a g p with
    | none=>0
    | some w=>actualOutputCoefficient o w

local notation "F"=>actualIntrinsicOptionObserverJan02 len compile l o

/-- Borel in the actual joint frozen/frame/priority variables,
for each literal tag, colour and mark. This is stronger than
measurability of a final already integrated number. -/
def ActualIntrinsicOptionJointBorelJan02:Prop:=
  ∀tag:Tag,∀c a,Measurable (fun z:Frozen×(Frame×Priority)=>F (tag,z.1) c a z.2.1 z.2.2)

/-- Same actual coefficient pointwise bounded by the literal
finite-stage cap (zero on absence). No prior averaging or
conditioning on local presence. -/
def ActualIntrinsicOptionPointCapJan02(M:ℝ):Prop:=
  ∀s c a g p,‖F s c a g p‖≤M

theorem actualIntrinsicOptionAuxIntegrableJan02
    (hB:ActualIntrinsicOptionJointBorelJan02 len compile l o)
    (M:ℝ)(hCap:ActualIntrinsicOptionPointCapJan02 len compile l o M)(s:Sample):
    AuxIntegrable len (F s):=by
  classical
  have hj:∀c a,Measurable (fun z:Frame×Priority=>F s c a z.1 z.2):=by
    intro c a
    exact (hB s.1 c a).comp (measurable_const.prodMk measurable_id)
  constructor
  · intro c a g
    have hm:Measurable (F s c a g):=(hj c a).comp (measurable_const.prodMk measurable_id)
    exact (integrable_const M).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall (hCap s c a g))
  · intro c a
    have hm:StronglyMeasurable (fun g:Frame=>∫p:Priority,F s c a g p ∂μP):=
      (hj c a).stronglyMeasurable.integral_prod_right'
    refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
    apply Filter.Eventually.of_forall
    intro g
    have h:=norm_integral_le_of_norm_le
      (μ:=μP) (f:=F s c a g) (integrable_const M)
      (Filter.Eventually.of_forall (hCap s c a g))
    simpa using h

/-- Parameter measurability of the actual original nested
integral, not an interchange of independent frame draws. -/
theorem actualIntrinsicOptionRepairReadBorelJan02
    (hB:ActualIntrinsicOptionJointBorelJan02 len compile l o)(tag:Tag):
    Measurable (fun V:Frozen=>repairAuxRead len (F (tag,V))):=by
  classical
  have hJ:∀c a,Measurable (fun z:(Frozen×Frame)×Priority=>
      F (tag,z.1.1) c a z.1.2 z.2):=by
    intro c a
    exact (hB tag c a).comp ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hp:∀c a,StronglyMeasurable (fun z:Frozen×Frame=>
      ∫p:Priority,F (tag,z.1) c a z.2 p ∂μP):=
    fun c a=>(hJ c a).stronglyMeasurable.integral_prod_right'
  have hg:∀c a,Measurable (fun V:Frozen=>∫g:Frame,
      ∫p:Priority,F (tag,V) c a g p ∂μP ∂μG):=
    fun c a=>(hp c a).integral_prod_right'.measurable
  unfold repairAuxRead
  exact Finset.measurable_sum _ (fun c _=>Finset.measurable_sum _ (fun a _=>
    ((hg c a).mul measurable_const).mul measurable_const))

/-- Tag-by-tag true frozen Haar integrability. The same
sample s is used inside every auxiliary integral. -/
theorem actualIntrinsicOptionFrozenHaarIntegrableJan02
    (hl:∀c,cycleTotal (len c)≠0)
    (hB:ActualIntrinsicOptionJointBorelJan02 len compile l o)
    (M:ℝ)(hM:0≤M)(hCap:ActualIntrinsicOptionPointCapJan02 len compile l o M)(tag:Tag):
    Integrable (fun V:Frozen=>repairAuxRead len (F (tag,V))) μF:=by
  refine (integrable_const M).mono'
    (actualIntrinsicOptionRepairReadBorelJan02 len compile l o hB tag).aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro V
  exact actualRepairAuxNormBound432 len hl _ 
    (actualIntrinsicOptionAuxIntegrableJan02 len compile l o hB M hCap (tag,V))
    M hM (hCap (tag,V))

theorem actualIntrinsicOptionOriginalReferenceAdmittedJan02
    (hl:∀c,cycleTotal (len c)≠0)
    (hB:ActualIntrinsicOptionJointBorelJan02 len compile l o)
    (M:ℝ)(hM:0≤M)(hCap:ActualIntrinsicOptionPointCapJan02 len compile l o M):
    (actualOldReverseFullRawReference432 U treeW treeUnit (I:=I)(J:=J)).Adm
      (fun s=>repairAuxRead len (F s)):=by
  change ∀tag:Tag,Integrable (fun V:Frozen=>repairAuxRead len (F (tag,V))) μF
  exact actualIntrinsicOptionFrozenHaarIntegrableJan02 len compile l o hl hB M hM hCap

end
end Step17Source.Occupied.Marked
