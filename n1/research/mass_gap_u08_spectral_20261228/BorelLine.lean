import XuGap.BorelWords

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Measurability of the linear response on a positive-height mark

The extension outside support is a measurable representative only.
No inverse at the origin enters the marked sum.
-/

variable {I T : Type} [Fintype I] [MeasurableSpace T]

def MatrixEntries (A : T → Matrix I I ℂ) : Prop :=
  ∀ i j, Measurable (fun t => A t i j)

theorem MatrixEntries.prod {A B : T → Matrix I I ℂ} (a : MatrixEntries A) (b : MatrixEntries B) :
    MatrixEntries (fun t => A t * B t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun k _ => (a i k).mul (b k j)

theorem MatrixEntries.bilinear {A : T → Matrix I I ℂ} (a : MatrixEntries A)
    {x y : T → I → ℂ} (hx : Measurable x) (hy : Measurable y) :
    Measurable (fun t => (x t ᵥ* A t) ⬝ᵥ y t) := by
  change Measurable (fun t => ∑ i, (∑ j, x t j * A t j i) * y t i)
  apply Finset.measurable_sum
  intro i _
  exact (Finset.measurable_sum univ fun j _ =>
    (measurable_pi_iff.mp hx j).mul (a j i)).mul (measurable_pi_iff.mp hy i)

variable (r : XuGap.ActualU1FiniteRegulator)

def measuredLine (U : r.gaugeConfig) (s : ℝ) : Op r.geometry.n :=
  ((s:ℂ)⁻¹ • (bAtom r U s * star (overlapExt r U)) - bAtom r U s) * (-charge)

theorem measuredLine_eq {U : r.gaugeConfig} (ha : gaugeDensity r.beta U ≠ 0) (s : ℝ) :
    measuredLine r U s = lineAtom U s := by
  rw [measuredLine,bAtom_eq r ha,overlapExt_actual r U ha,lineAtom,centeredAtom,inverseAtom]

theorem measuredLine_entries {s : r.gaugeConfig → ℝ} (hs : Measurable s) :
    MatrixEntries (fun U => measuredLine r U (s U)) := by
  have a : MatrixEntries (fun U => bAtom r U (s U)) := bAtom_entry r hs
  have b : MatrixEntries (fun U => star (overlapExt r U)) := by
    intro i j
    exact ((overlapExt_continuous r).star.matrix_elem i j).measurable
  have c : Measurable (fun U => (s U:ℂ)⁻¹) := (Complex.continuous_ofReal.measurable.comp hs).inv
  apply MatrixEntries.prod (B := fun _ : r.gaugeConfig => -charge)
  · intro i j
    exact (c.mul ((a.prod b) i j)).sub (a i j)
  · exact fun _ _ => measurable_const

#print axioms XuGap.OriginalMeasure.Occupied.MatrixEntries.prod
#print axioms XuGap.OriginalMeasure.Occupied.MatrixEntries.bilinear
#print axioms XuGap.OriginalMeasure.Occupied.measuredLine_eq
#print axioms XuGap.OriginalMeasure.Occupied.measuredLine_entries

end XuGap.OriginalMeasure.Occupied
