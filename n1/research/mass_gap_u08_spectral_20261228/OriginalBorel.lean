import XuGap.MeasurableProjection
import XuGap.LocalKernels

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Measurable representatives on the original gauge space

The continuous extension is evaluated only where it agrees with
the original overlap, or is paired with a vanishing density.
-/

open XuGap.ActualU1GaugeContinuityU01

variable (r : XuGap.ActualU1FiniteRegulator)

theorem active_measurable : MeasurableSet {U : r.gaugeConfig | gaugeDensity r.beta U ≠ 0} :=
  (isOpen_ne_fun (gaugeDensity_continuous _) continuous_const).measurableSet

def gramExtension (U : r.gaugeConfig) : Op r.geometry.n :=
  (chir * overlapExt r U) * (chir * overlapExt r U)

theorem gram_extension_continuous : Continuous (gramExtension r) := by
  have c : Continuous (fun U => chir * overlapExt r U) :=
    continuous_const.mul (overlapExt_continuous r)
  exact c.mul c

theorem gram_extension_eq {U : r.gaugeConfig} (ha : gaugeDensity r.beta U ≠ 0) :
    gramExtension r U = singularGram U := by
  rw [gramExtension,overlapExt_actual r U ha]
  rfl

def bAtom (U : r.gaugeConfig) (s : ℝ) : Op r.geometry.n :=
  blockOf (zeroSelector (entriesOf (gramExtension r U - (s:ℂ) • 1)))

theorem bAtom_eq {U : r.gaugeConfig} (ha : gaugeDensity r.beta U ≠ 0) (s : ℝ) :
    bAtom r U s = atom U s := by
  rw [bAtom,gram_extension_eq r ha]
  have h := atom_fibre ha s
  let A := entriesOf (singularGram U - (s:ℂ) • 1)
  exact congrArg blockOf (selected_projection (A := A) (P := atom U s) h)

theorem bAtom_measurable {s : r.gaugeConfig → ℝ} (hs : Measurable s) :
    Measurable (fun U => entriesOf (bAtom r U (s U))) := by
  have q : Measurable (fun U => entriesOf (gramExtension r U - (s U:ℂ) • 1)) := by
    apply measurable_pi_lambda
    intro i
    apply measurable_pi_lambda
    intro j
    have e : Continuous (fun U => gramExtension r U i j) :=
      (gram_extension_continuous r).matrix_elem i j
    exact e.measurable.sub
      ((Complex.continuous_ofReal.measurable.comp hs).mul (measurable_const (a := (1 : Op r.geometry.n) i j)))
  simp only [bAtom,entries_retract]
  exact measurable_projector.comp q

theorem bAtom_entry {s : r.gaugeConfig → ℝ} (hs : Measurable s)
    (i j : r.slots) : Measurable (fun U => bAtom r U (s U) i j) :=
  measurable_pi_iff.mp (measurable_pi_iff.mp (bAtom_measurable r hs) i) j

#print axioms XuGap.OriginalMeasure.Occupied.active_measurable
#print axioms XuGap.OriginalMeasure.Occupied.gram_extension_continuous
#print axioms XuGap.OriginalMeasure.Occupied.gram_extension_eq
#print axioms XuGap.OriginalMeasure.Occupied.bAtom_eq
#print axioms XuGap.OriginalMeasure.Occupied.bAtom_measurable
#print axioms XuGap.OriginalMeasure.Occupied.bAtom_entry

end XuGap.OriginalMeasure.Occupied
