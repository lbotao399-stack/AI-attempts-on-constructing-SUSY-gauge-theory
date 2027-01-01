import ActualOldNativeRawLocalTreeGauge432
import B7ActualOldRelativeGaugeSkewHaar432
import Mathlib.MeasureTheory.Group.Measure

/-! The true original arbitrary-L raw forest coordinate quotient.
Tree coordinates are retained and the free ones undergo the actual
rooted-field gauge skew. The theorem is on the bare physical product
Haar; an interacting density is a separate integrand. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 MeasureTheory B7ActualOldRelativeGaugeFiber
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : Measure.IsMulRightInvariant gaugeHaar:=by
  constructor
  intro u
  let μ:=Measure.map (·*u) XuGap.ActualSU2HaarU01.haar
  haveI:IsProbabilityMeasure μ:=Measure.isProbabilityMeasure_map (measurable_mul_const u).aemeasurable
  exact XuGap.ActualSU2HaarU01.haar_unique μ

variable (step:ActualOrdinaryHistoryStep)(hn:N.val=step.L*M.val)(tag:Site M.val→FrameOrder)
local notation "Mask" => actualOldNativeRawLocalTreeMask432 step.L step.hL hn tag
abbrev RawLocalTreeEdge432:Type:={e:Link N.val // Mask e=true}
abbrev RawLocalFreeEdge432:Type:={e:Link N.val // ¬Mask e=true}
local instance : Fintype (RawLocalTreeEdge432 step hn tag):=Fintype.ofFinite _
local instance : Fintype (RawLocalFreeEdge432 step hn tag):=Fintype.ofFinite _

def actualOldRawLocalTreePartition432:RawLocalTreeEdge432 step hn tag⊕RawLocalFreeEdge432 step hn tag≃Link N.val:=by
  classical
  exact Equiv.sumCompl (fun e=>Mask e=true)

def actualOldRawLocalFillTree432(t:RawLocalTreeEdge432 step hn tag→SU2):Config N.val:=
  fun e=>if h:Mask e=true then t ⟨e,h⟩ else 1

def actualOldRawLocalFillFree432(t:RawLocalFreeEdge432 step hn tag→SU2):Config N.val:=
  fun e=>if h:¬Mask e=true then t ⟨e,h⟩ else 1

theorem actualOldRawLocalGaugeTreeRead432(U:Config N.val):
    actualOldNativeRawLocalTreeGauge432 step hn tag U=
      actualOldNativeRawLocalTreeGauge432 step hn tag
        (actualOldRawLocalFillTree432 step hn tag (fun e=>U e.1)):=by
  apply actualOldNativeRawLocalTreeGaugeDepends432
  intro e he
  simp [actualOldRawLocalFillTree432,he]

theorem actualOldRawLocalFillTreeMeas432(e:Link N.val):
    Measurable (fun t:RawLocalTreeEdge432 step hn tag→SU2=>actualOldRawLocalFillTree432 step hn tag t e):=by
  classical
  by_cases h:Mask e=true
  · simpa [actualOldRawLocalFillTree432,h] using measurable_pi_apply (⟨e,h⟩:RawLocalTreeEdge432 step hn tag)
  · simp [actualOldRawLocalFillTree432,h]

theorem actualOldRawLocalTreeTransportMeas432(x:Site N.val)(p:List Step):
    Measurable (fun t:RawLocalTreeEdge432 step hn tag→SU2=>
      signedTransport (actualOldRawLocalFillTree432 step hn tag t) x p):=by
  induction p generalizing x with
  | nil=>exact measurable_const
  | cons s p ih=>
    simp only [signedTransport]
    apply Measurable.mul _ (ih (stepEnd x s))
    cases s with
    | inl j=>exact actualOldRawLocalFillTreeMeas432 step hn tag (x,j)
    | inr j=>exact (actualOldRawLocalFillTreeMeas432 step hn tag (retreat x j,j)).inv

theorem actualOldRawLocalGaugeMeas432(x:Site N.val):
    Measurable (fun t:RawLocalTreeEdge432 step hn tag→SU2=>
      actualOldNativeRawLocalTreeGauge432 step hn tag (actualOldRawLocalFillTree432 step hn tag t) x):=
  actualOldRawLocalTreeTransportMeas432 step hn tag _ _

def actualOldRawLocalGaugeLeft432(t:RawLocalTreeEdge432 step hn tag→SU2):RawLocalFreeEdge432 step hn tag→SU2:=
  fun e=>actualOldNativeRawLocalTreeGauge432 step hn tag (actualOldRawLocalFillTree432 step hn tag t) e.1.1
def actualOldRawLocalGaugeRight432(t:RawLocalTreeEdge432 step hn tag→SU2):RawLocalFreeEdge432 step hn tag→SU2:=
  fun e=>(actualOldNativeRawLocalTreeGauge432 step hn tag
    (actualOldRawLocalFillTree432 step hn tag t) (advance e.1.1 e.1.2))⁻¹

theorem actualOldRawLocalGaugeLeftMeas432:
    Measurable (actualOldRawLocalGaugeLeft432 step hn tag):=
  measurable_pi_lambda _ (fun e=>actualOldRawLocalGaugeMeas432 step hn tag e.1.1)
theorem actualOldRawLocalGaugeRightMeas432:
    Measurable (actualOldRawLocalGaugeRight432 step hn tag):=
  measurable_pi_lambda _ (fun e=>(actualOldRawLocalGaugeMeas432 step hn tag (advance e.1.1 e.1.2)).inv)

abbrev actualOldRawLocalTreeMeasure432:Measure (RawLocalTreeEdge432 step hn tag→SU2):=
  Measure.pi (fun _=>gaugeHaar)
abbrev actualOldRawLocalFreeMeasure432:Measure (RawLocalFreeEdge432 step hn tag→SU2):=
  Measure.pi (fun _=>gaugeHaar)
local instance : IsProbabilityMeasure (actualOldRawLocalTreeMeasure432 step hn tag):=by
  unfold actualOldRawLocalTreeMeasure432;infer_instance
local instance : IsProbabilityMeasure (actualOldRawLocalFreeMeasure432 step hn tag):=by
  unfold actualOldRawLocalFreeMeasure432;infer_instance

def actualOldRawLocalGaugeCoordinates432:
    Config N.val≃ᵐ (RawLocalTreeEdge432 step hn tag→SU2)×(RawLocalFreeEdge432 step hn tag→SU2):=
  ((MeasurableEquiv.piCongrLeft (fun _:Link N.val=>SU2) (actualOldRawLocalTreePartition432 step hn tag)).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _:RawLocalTreeEdge432 step hn tag⊕RawLocalFreeEdge432 step hn tag=>SU2))).trans
    (relativeGaugeEquiv (actualOldRawLocalGaugeLeft432 step hn tag) (actualOldRawLocalGaugeRight432 step hn tag)
      (actualOldRawLocalGaugeLeftMeas432 step hn tag) (actualOldRawLocalGaugeRightMeas432 step hn tag))

theorem actualOldRawLocalGaugeCoordinatesMeasure432:
    MeasurePreserving (actualOldRawLocalGaugeCoordinates432 step hn tag) (linkMeasure N.val)
      ((actualOldRawLocalTreeMeasure432 step hn tag).prod (actualOldRawLocalFreeMeasure432 step hn tag)):=by
  have h0:=(measurePreserving_piCongrLeft (fun _:Link N.val=>gaugeHaar)
    (actualOldRawLocalTreePartition432 step hn tag)).symm
    (MeasurableEquiv.piCongrLeft (fun _:Link N.val=>SU2) (actualOldRawLocalTreePartition432 step hn tag))
  have h1:=measurePreserving_sumPiEquivProdPi
    (fun _:RawLocalTreeEdge432 step hn tag⊕RawLocalFreeEdge432 step hn tag=>gaugeHaar)
  have h2:=relative_gauge_measure (actualOldRawLocalTreeMeasure432 step hn tag)
    (actualOldRawLocalFreeMeasure432 step hn tag) (actualOldRawLocalGaugeLeft432 step hn tag)
    (actualOldRawLocalGaugeRight432 step hn tag) (actualOldRawLocalGaugeLeftMeas432 step hn tag)
    (actualOldRawLocalGaugeRightMeas432 step hn tag)
  convert h2.comp (h1.comp h0) using 1 <;> rfl

theorem actualOldRawLocalGaugeCoordinatesFirst432(U:Config N.val)(e:RawLocalTreeEdge432 step hn tag):
    (actualOldRawLocalGaugeCoordinates432 step hn tag U).1 e=U e.1:=rfl

theorem actualOldRawLocalGaugeCoordinatesSecond432(U:Config N.val)(e:RawLocalFreeEdge432 step hn tag):
    (actualOldRawLocalGaugeCoordinates432 step hn tag U).2 e=
      actualOldNativeRawLocalTreeGauge432 step hn tag U e.1.1*U e.1*
      (actualOldNativeRawLocalTreeGauge432 step hn tag U (advance e.1.1 e.1.2))⁻¹:=by
  change actualOldNativeRawLocalTreeGauge432 step hn tag
      (actualOldRawLocalFillTree432 step hn tag (fun e=>U e.1)) e.1.1*U e.1*
    (actualOldNativeRawLocalTreeGauge432 step hn tag
      (actualOldRawLocalFillTree432 step hn tag (fun e=>U e.1)) (advance e.1.1 e.1.2))⁻¹=_
  rw [←actualOldRawLocalGaugeTreeRead432 step hn tag U]

theorem actualOldRawLocalGaugeCoordinatesReduced432(U:Config N.val):
    actualOldRawLocalFillFree432 step hn tag (actualOldRawLocalGaugeCoordinates432 step hn tag U).2=
      fun e=>actualOldNativeRawLocalTreeGauge432 step hn tag U e.1*U e*
      (actualOldNativeRawLocalTreeGauge432 step hn tag U (advance e.1 e.2))⁻¹:=by
  funext e
  by_cases h:Mask e=true
  · rw [actualOldRawLocalFillFree432,dif_neg (not_not_intro h)]
    exact (actualOldNativeRawLocalTreeGaugeMaskOne432 step hn tag U e h).symm
  · rw [actualOldRawLocalFillFree432,dif_pos h]
    exact actualOldRawLocalGaugeCoordinatesSecond432 step hn tag U ⟨e,h⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalGaugeCoordinatesMeasure432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalGaugeCoordinatesFirst432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalGaugeCoordinatesSecond432
#print axioms Step17Source.Occupied.Marked.actualOldRawLocalGaugeCoordinatesReduced432
