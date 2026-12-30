import XuGap.WardTaperPhysical

/-!
# Actual product Haar translations and a finite covering inequality
-/

noncomputable section
open scoped Matrix BigOperators ComplexOrder ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.OriginalMeasure.Occupied XuGap.ActualU1SourceWellDefinedU01
open XuGap.WardImbalance
open MeasureTheory XuGap.ActualU1GaugeContinuityU01 XuGap.ActualU1AdmittedPolarityU01
namespace XuGap.WardTaper

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem preserve (g : Config n) :
    MeasurePreserving (fun U => g*U) (linkMeasure n) (linkMeasure n) :=
  measurePreserving_pi (fun _ : Link n => gaugeHaar) (fun _ => gaugeHaar)
    (f := fun i x => g i * x) (fun i => measurePreserving_mul_left gaugeHaar (g i))

theorem shift_int (β : ℝ) (a : Slot n → ℝ) (g : Config n) :
    Integrable (fun U => density β a (g*U)) (linkMeasure n) :=
  ((preserve g).integrable_comp (density_int β a).aestronglyMeasurable).mpr (density_int β a)

theorem shift_integral (β : ℝ) (a : Slot n → ℝ) (g : Config n) :
    ∫ U, density β a (g*U) ∂linkMeasure n = total β a := by
  have h := preserve g
  have hm : AEStronglyMeasurable (density β a) ((linkMeasure n).map fun U => g*U) :=
    by rw [h.map_eq]; exact (density_int β a).aestronglyMeasurable
  rw [← integral_map h.measurable.aemeasurable hm,h.map_eq]
  rfl

def probability (β : ℝ) (a : Slot n → ℝ) (S : Set (Config n)) :=
  (∫ U in S, density β a U ∂linkMeasure n) / total β a

#print axioms XuGap.WardTaper.preserve
#print axioms XuGap.WardTaper.shift_int
#print axioms XuGap.WardTaper.shift_integral
#print axioms XuGap.WardTaper.probability

end XuGap.WardTaper
