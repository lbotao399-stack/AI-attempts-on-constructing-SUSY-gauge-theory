import B7ActualOldNativeSameRawHaarCoordinates432
import B7ActualOldDoubledRetainedMeasurableFiber432

/-! Direct full original physical raw 2n Haar source Fubini client.
The retained variables are the actual two-half link products. -/
noncomputable section
namespace B7ActualOldNativeDoubledNode
open MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open B7ActualOldDoubledHaarCoordinates B7ActualOldUndividedFiber
variable {n:ℕ} [NeZero n] [n.AtLeastTwo]
local instance : Fintype (Unused n) := by unfold Unused; exact Fintype.ofFinite _
local instance : Measure.IsMulRightInvariant gaugeHaar := old_haar_right

abbrev Aux (n:ℕ) [NeZero n] := Config n × (Unused n→SU2)
def nativeAuxMeasure : Measure (Aux n) :=
  (linkMeasure n).prod (Measure.pi (fun _ : Unused n=>gaugeHaar))

local instance : IsProbabilityMeasure (linkMeasure n) := by unfold linkMeasure; infer_instance
local instance : IsProbabilityMeasure (nativeAuxMeasure (n:=n)) := by unfold nativeAuxMeasure; infer_instance

def rawRetainedEquiv : Config (2*n) ≃ᵐ Config n × Aux n :=
  retainedEquiv actualEdgePartition

theorem rawRetainedFirst (U:Config (2*n)) (e:Link n) :
    (rawRetainedEquiv U).1 e=U (alpha e)*U (delta e) := rfl

theorem rawRetainedMeasure :
    MeasurePreserving (rawRetainedEquiv (n:=n)) (linkMeasure (2*n))
      ((linkMeasure n).prod nativeAuxMeasure) :=
  retained_measure gaugeHaar actualEdgePartition

variable {V:Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
def rawMoment (F:Config (2*n)→V) (l:Config n) : V :=
  rawFiber nativeAuxMeasure rawRetainedEquiv F l

theorem raw_integrated_moment (F:Config (2*n)→V)
    (hF:Integrable F (linkMeasure (2*n))) :
    ∫ U,F U ∂(linkMeasure (2*n))=
      ∫ l,rawMoment F l ∂(linkMeasure n) :=
  raw_integral _ _ _ rawRetainedEquiv rawRetainedMeasure F hF

def sameRawEffectiveScalar (g:Config (2*n)→ℂ) (l:Config n) : ℂ :=
  effectiveScalar nativeAuxMeasure rawRetainedEquiv g l

theorem retained_word_factor (g:Config (2*n)→ℂ)(F:Config n→V)
    (h:Integrable (fun U=>g U • F (rawRetainedEquiv U).1) (linkMeasure (2*n))) :
    ∫ U,g U • F (rawRetainedEquiv U).1 ∂(linkMeasure (2*n))=
      ∫ l,sameRawEffectiveScalar g l • F l ∂(linkMeasure n) :=
  retained_vector _ _ _ rawRetainedEquiv rawRetainedMeasure g F h

theorem actual_same_raw_normalized_read (g W R:Config (2*n)→ℂ)
    (hW:Integrable (fun U=>g U*W U) (linkMeasure (2*n)))
    (hR:Integrable (fun U=>g U*R U) (linkMeasure (2*n))) :
    (∫ U,g U*R U ∂(linkMeasure (2*n)))/(∫ U,g U*W U ∂(linkMeasure (2*n)))=
      (∫ l,rawMoment (fun U=>g U*R U) l ∂(linkMeasure n))/
        (∫ l,rawMoment (fun U=>g U*W U) l ∂(linkMeasure n)) :=
  raw_normalized_read _ _ _ rawRetainedEquiv rawRetainedMeasure g W R hW hR

end B7ActualOldNativeDoubledNode
