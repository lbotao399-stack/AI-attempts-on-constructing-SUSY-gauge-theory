import XuGap.ActualRepairChosenDeckChartDec30
import XuGap.ActualRepairInvariantPartitionDec30
import Mathlib.MeasureTheory.Constructions.Pi

namespace XuGap.ActualRepairOrbitMeasureDec30
noncomputable section
open MeasureTheory Set
open XuGap.ActualSU2HaarU01
open XuGap.ActualRepairCenterChartDec30
open XuGap.ActualRepairOddSignDec30

def centerBit (b : Bool) : G := if b then centerMinus else 1

theorem section_center (b : Bool) (g : G) :
    selector (centerBit b*g)*(centerBit b*g)=selector g*g := by
  cases b
  · simp [centerBit]
  · simp only [centerBit, if_true]
    rw [selector_odd]
    calc
      centerMinus * selector g * (centerMinus * g) =
          selector g * ((centerMinus*centerMinus)*g) := by
        rw [center_comm (selector g)]
        group
      _ = _ := by rw [center_sq,one_mul]

variable {I : Type*} [Fintype I]
def bitAction (z : I → Bool) (g : I → G) : I → G :=
  fun i => centerBit (z i) * g i

def frameSection (g : I → G) : I → G :=
  fun i => selector (g i) * g i

omit [Fintype I] in
theorem frameSection_invariant (z : I → Bool) (g : I → G) :
    frameSection (bitAction z g) = frameSection g := by
  funext i
  exact section_center (z i) (g i)

omit [Fintype I] in
theorem frameSection_measurable : Measurable (frameSection (I:=I)) := by
  apply measurable_pi_lambda
  intro i
  exact ((selector_measurable.comp (measurable_pi_apply i)).mul (measurable_pi_apply i))

def framesHaar : Measure (I→G) := Measure.pi fun _ => haar

theorem bitAction_preserving (z : I→Bool) :
    MeasurePreserving (bitAction z) framesHaar framesHaar := by
  change MeasurePreserving (fun (g:I→G) i=>centerBit (z i)*g i)
    (Measure.pi fun _ :I=>haar) (Measure.pi fun _ :I=>haar)
  exact measurePreserving_pi (fun _ :I=>haar) (fun _ :I=>haar)
    (f:=fun i g=>centerBit (z i)*g)
    (fun i=>measurePreserving_mul_left haar (centerBit (z i)))

/-- This is the actual Haar-frame effective read. The Boolean output
is a literal site-center roster. κ is the measurable rooted
whole-component chart choice applied to the center-invariant section. -/
def effectiveFrame (κ : (I→G) → (I→Bool)) (g : I→G) : I→G :=
  bitAction (κ (frameSection g)) g

theorem effectiveFrame_preserving (κ : (I→G) → (I→Bool))
    (hκ : Measurable κ) :
    MeasurePreserving (effectiveFrame κ) framesHaar framesHaar := by
  exact invariant_partition_preserving framesHaar bitAction
    (fun g=>κ (frameSection g)) (hκ.comp frameSection_measurable)
    bitAction_preserving (fun z g=>congrArg κ (frameSection_invariant z g))

omit [Fintype I] in
theorem effectiveFrame_involutive (κ : (I→G) → (I→Bool)) :
    Function.Involutive (effectiveFrame κ) := by
  intro g
  unfold effectiveFrame
  rw [frameSection_invariant]
  funext i
  unfold bitAction
  cases (κ (frameSection g) i) <;> simp [centerBit,←mul_assoc,center_sq]

end
end XuGap.ActualRepairOrbitMeasureDec30
#print axioms XuGap.ActualRepairOrbitMeasureDec30.frameSection_invariant
#print axioms XuGap.ActualRepairOrbitMeasureDec30.bitAction_preserving
#print axioms XuGap.ActualRepairOrbitMeasureDec30.effectiveFrame_preserving
#print axioms XuGap.ActualRepairOrbitMeasureDec30.effectiveFrame_involutive

namespace XuGap.ActualRepairOrbitMeasureDec30
noncomputable section
open MeasureTheory Set
open XuGap.ActualRepairCenterChartDec30
open XuGap.ActualRepairOddSignDec30

theorem selector_center_cases (g : G) :
    selector g=1 ∨ selector g=centerMinus := by
  classical
  unfold selector
  split <;> simp

variable {I : Type*} {E : I→I→Type*}
theorem treeFrame_center (W : EdgeField E) {r x:I} (p:Route E r x) :
    frame selector W p=1 ∨ frame selector W p=centerMinus := by
  induction p with
  | nil => simp [frame]
  | @snoc x y p e ih =>
    simp only [frame]
    rcases ih with h|h <;> rcases selector_center_cases (W x y e) with h'|h' <;>
      rw [h,h'] <;> simp [center_sq]

theorem treeFrame_measurable (U : EdgeField E) {r x:I} (p:Route E r x) :
    Measurable (fun (g:I→G) => frame selector (gauge U g) p) := by
  induction p with
  | nil => simpa only [frame] using (measurable_const : Measurable (fun _ : I→G => (1:G)))
  | @snoc x y p e ih =>
    simp only [frame]
    apply ih.mul
    apply selector_measurable.comp
    unfold gauge
    exact ((measurable_pi_apply x).mul measurable_const).mul (measurable_pi_apply y).inv

def treeBits (U:EdgeField E) {r:I} (paths:∀ x,Route E r x) (g:I→G) : I→Bool :=
  fun i => by
    classical
    exact if frame selector (gauge U g) (paths i)=centerMinus then true else false

theorem treeBits_measurable (U:EdgeField E) {r:I} (paths:∀ x,Route E r x) :
    Measurable (treeBits U paths) := by
  classical
  apply measurable_pi_lambda
  intro i
  exact Measurable.ite ((measurableSet_singleton centerMinus).preimage
    (treeFrame_measurable U (paths i))) measurable_const measurable_const

theorem treeBits_actual (U:EdgeField E) {r:I} (paths:∀ x,Route E r x) (g:I→G) (i:I) :
    centerBit (treeBits U paths g i)=frame selector (gauge U g) (paths i) := by
  classical
  have hc:=treeFrame_center (gauge U g) (paths i)
  unfold treeBits
  by_cases h:frame selector (gauge U g) (paths i)=centerMinus
  · simp [h,centerBit]
  · rcases hc with hc|hc
    · rw [if_neg h]
      exact hc.symm
    · exact False.elim (h hc)

/-- Held true component input and actual route roster. No independent
measurable center selector remains to be supplied: κ is the original
actual SU2 odd sign chart along the supplied tree. -/
theorem actualTreeFrame_preserving [Fintype I] (U:EdgeField E) {r:I}
    (paths:∀ x,Route E r x) :
    MeasurePreserving
      (fun (g:I→G) i=>frame selector (gauge U (frameSection g)) (paths i)*g i)
      framesHaar framesHaar := by
  have h:=effectiveFrame_preserving (treeBits U paths) (treeBits_measurable U paths)
  have heq : effectiveFrame (treeBits U paths) =
      (fun (g:I→G) i=>frame selector (gauge U (frameSection g)) (paths i)*g i) := by
    funext g i
    unfold effectiveFrame bitAction
    rw [treeBits_actual]
  rw [heq] at h
  exact h

end
end XuGap.ActualRepairOrbitMeasureDec30
#print axioms XuGap.ActualRepairOrbitMeasureDec30.treeFrame_measurable
#print axioms XuGap.ActualRepairOrbitMeasureDec30.treeBits_actual
#print axioms XuGap.ActualRepairOrbitMeasureDec30.actualTreeFrame_preserving
