import XuGap.ForwardFinite
import XuGap.ActualRepairInstructionJoint948
import XuGap.ActualRepairInstructionCyclePositive948

/-!
# A single complete repair sample on one lattice

The colours have the cyclic deletion law. The Haar frames and
continuous priorities live on the original physical site roster.
-/

noncomputable section
open MeasureTheory
open XuGap.ActualSU2HaarU01 (SU2 haar)
open XuGap.ActualRepairInstructionCycleWeight948
open XuGap.ActualRepairInstructionCyclePositive948
open XuGap.ActualRepairInstructionJoint948
namespace XuGap.Forward

variable {C : Type} [Fintype C] [DecidableEq C] (len : C → ℕ)
variable (A G X : Type) [Fintype A] [DecidableEq A] [Fintype G] [Fintype X]
    [MeasurableSpace G] [MeasurableSingletonClass G]

abbrev Repair := Colours len × (A → G) × (X → SU2) × (X → ℝ)

def frames : Measure ((X → SU2) × (X → ℝ)) :=
  (Measure.pi fun _ : X => haar).prod (Measure.pi fun _ : X => priorities)

def auxiliaryLaw : Measure (Repair len A G X) :=
  (table (colourWeight len)).prod ((table (markWeight (Aux := A) (G := G))).prod (frames X))

omit [DecidableEq C] in
theorem colour_positive (q : Colours len) : 0 ≤ colourWeight len q :=
  Finset.prod_nonneg fun _ _ => cycle_probability_nonnegative _ _

omit [DecidableEq A] [MeasurableSpace G] [MeasurableSingletonClass G] in
theorem mark_positive (m : A → G) : 0 ≤ markWeight m := by
  exact Finset.prod_nonneg fun _ _ => inv_nonneg.mpr (Nat.cast_nonneg _)

theorem colour_probability (hl : ∀ c, 2 ≤ len c) :
    IsProbabilityMeasure (table (colourWeight len)) :=
  table_probability _ (colour_positive len)
    (colour_weight_unit _ fun c => (cycle_total_positive _ (hl c)).ne')

theorem mark_probability [Nonempty G] :
    IsProbabilityMeasure (table (markWeight (Aux := A) (G := G))) :=
  table_probability _ (mark_positive A G) mark_weight_unit

theorem frame_probability : IsProbabilityMeasure (frames X) := by
  unfold frames
  infer_instance

theorem auxiliary_probability [Nonempty G] (hl : ∀ c, 2 ≤ len c) :
    IsProbabilityMeasure (auxiliaryLaw len A G X) := by
  haveI := frame_probability X
  haveI := colour_probability len hl
  haveI := mark_probability A G
  unfold auxiliaryLaw
  infer_instance

#print axioms XuGap.Forward.Repair
#print axioms XuGap.Forward.frames
#print axioms XuGap.Forward.auxiliaryLaw
#print axioms XuGap.Forward.colour_positive
#print axioms XuGap.Forward.mark_positive
#print axioms XuGap.Forward.colour_probability
#print axioms XuGap.Forward.mark_probability
#print axioms XuGap.Forward.frame_probability
#print axioms XuGap.Forward.auxiliary_probability

end XuGap.Forward
