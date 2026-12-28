import XuGap.EquationDeletions
import XuGap.AppendingRows

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# The actual deletion rows have continuous representatives
-/

open XuGap.ActualU1AdmittedPolarityU01 XuGap.ActualU1SourceWellDefinedU01

variable (r : XuGap.ActualU1FiniteRegulator)

def dxRow (g : SourceRow r) : SourceRow r := fun U => g U ᵥ* overlap U

def dxKernel (g : SourceRow r) : SourceRow r :=
  fun U => g U ᵥ* ((1 - overlap U) * (-charge))

def rawEquation (g : SourceRow r) : SourceRow r := fun U => r.physicalEquationRow U (g U)

def rawKernel (g : SourceRow r) : SourceRow r := fun U => -eqDual r (g U)

theorem covered_right {g : SourceRow r} (hg : Covered r g)
    (M : r.gaugeConfig → Op r.geometry.n) (h : Covered r M) :
    Covered r (fun U => g U ᵥ* M U) := by
  obtain ⟨f,c,e⟩ := hg
  obtain ⟨A,a,t⟩ := h
  refine ⟨fun U => f U ᵥ* A U,?_,fun U ha => by simp only [e U ha,t U ha]⟩
  apply continuous_pi
  intro j
  apply continuous_finset_sum
  intro i _
  exact ((continuous_apply i).comp c).mul
    ((continuous_apply j).comp ((continuous_apply i).comp a))

def overlapExt (U : r.gaugeConfig) : Op r.geometry.n :=
  (1/2:ℂ) • (1 + chir * polarityExtension (wilsonH U))

theorem overlapExt_continuous : Continuous (overlapExt r) :=
  continuous_const.smul (continuous_const.add (continuous_const.mul
    (polarityExtension_continuous.comp wilsonH_continuous)))

theorem overlapExt_actual (U : r.gaugeConfig) (h : gaugeDensity r.beta U ≠ 0) :
    overlapExt r U = overlap U := by
  rw [overlapExt,overlap,polarityExtension_eq_actual r.beta U (actual_slack_admitted r.beta U h)]

theorem covered_dx {g : SourceRow r} (h : Covered r g) : Covered r (dxRow r g) :=
  covered_right r h _ ⟨_,overlapExt_continuous r,fun U ha => (overlapExt_actual r U ha).symm⟩

theorem covered_dx_kernel {g : SourceRow r} (h : Covered r g) : Covered r (dxKernel r g) := by
  apply covered_right r h (fun U => (1 - overlap U) * (-charge))
  refine ⟨fun U => (1 - overlapExt r U) * (-charge),?_,?_⟩
  · exact (continuous_const.sub (overlapExt_continuous r)).mul continuous_const
  · intro U ha
    simp only [overlapExt_actual r U ha]

theorem covered_raw_kernel {g : SourceRow r} (h : Covered r g) : Covered r (rawKernel r g) := by
  obtain ⟨v,t,e⟩ := covered_right r h (fun _ => -charge) (continuous_covered _ continuous_const)
  refine ⟨fun U => -(((r.spacing * Real.sqrt r.spacing:ℝ):ℂ) • v U),
    (continuous_const.smul t).neg,?_⟩
  intro U ha
  simp only [rawKernel,eqDual,e U ha]

#print axioms XuGap.OriginalMeasure.Occupied.covered_right
#print axioms XuGap.OriginalMeasure.Occupied.overlapExt_continuous
#print axioms XuGap.OriginalMeasure.Occupied.overlapExt_actual
#print axioms XuGap.OriginalMeasure.Occupied.covered_dx
#print axioms XuGap.OriginalMeasure.Occupied.covered_dx_kernel
#print axioms XuGap.OriginalMeasure.Occupied.covered_raw_kernel

end XuGap.OriginalMeasure.Occupied
