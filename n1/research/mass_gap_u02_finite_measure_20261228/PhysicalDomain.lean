import XuGap.SourceDomain
import XuGap.SeparatedEquation

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure

/-!
# Finite microscopic rows on one and the same regulator

Continuous gauge factors can encode the coefficients of the smearing,
transport and finite composite sums. Equations use the literal physical row.
-/

open XuGap.ActualMicroscopicRowsU01

variable (r : XuGap.ActualU1FiniteRegulator)
abbrev SourceRow (r : XuGap.ActualU1FiniteRegulator) := r.gaugeConfig → r.slots → ℂ

inductive Microscopic : SourceRow r → Prop
  | fixed (f : r.slots → ℂ) : Microscopic (fun _ => f)
  | gluino (f : r.slots → ℂ) : Microscopic (fun _ => r.physicalFieldRow f)
  | current (x : Site r.geometry.n) (μ α : Fin 4) :
      Microscopic (fun U => supercurrentRow U x μ α)
  | curvature (x : Site r.geometry.n) (α : Fin 4) :
      Microscopic (fun U => curvatureTraceRow U x α)
  | equation {f : SourceRow r} : Microscopic f →
      Microscopic (fun U => r.physicalEquationRow U (f U))
  | add {f g : SourceRow r} : Microscopic f → Microscopic g →
      Microscopic (fun U => f U + g U)
  | smul {f : SourceRow r} {c : r.gaugeConfig → ℂ} : Continuous c → Microscopic f →
      Microscopic (fun U => c U • f U)

theorem covered_add {f g : SourceRow r} (hf : Covered r f) (hg : Covered r g) :
    Covered r (fun U => f U + g U) := by
  obtain ⟨F,hF,e⟩ := hf
  obtain ⟨G,hG,d⟩ := hg
  exact ⟨_,hF.add hG,fun U ha => congrArg₂ (· + ·) (e U ha) (d U ha)⟩

theorem covered_smul {f : SourceRow r} {c : r.gaugeConfig → ℂ}
    (hc : Covered r c) (hf : Covered r f) :
    Covered r (fun U => c U • f U) := by
  obtain ⟨C,hC,d⟩ := hc
  obtain ⟨F,hF,e⟩ := hf
  exact ⟨_,hC.smul hF,fun U ha => congrArg₂ (· • ·) (d U ha) (e U ha)⟩

theorem micro_covered {f : SourceRow r} (h : Microscopic r f) : Covered r f := by
  induction h with
  | fixed => exact continuous_covered r continuous_const
  | gluino => exact continuous_covered r continuous_const
  | current x μ α => exact continuous_covered r (XuGap.actual_supercurrentRow_continuous x μ α)
  | curvature x α => exact continuous_covered r (XuGap.actual_curvatureTraceRow_continuous x α)
  | equation _ ih => exact covered_equation r _ ih
  | add _ _ ih ig => exact covered_add r ih ig
  | smul hc _ ih => exact covered_smul r (continuous_covered r hc) ih

theorem micro_sum {ι : Type} (s : Finset ι) (f : ι → SourceRow r)
    (h : ∀ j ∈ s, Microscopic r (f j)) :
    Microscopic r (fun U => ∑ j ∈ s, f j U) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact .fixed 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i (mem_insert_self i s)) (ih (fun j hj => h j (mem_insert_of_mem hj)))

def PhysicalList (q : XuGap.ActualU1FiniteSourceRequest r) :=
  ∀ j, Microscopic r (fun U => q.rows U j)

theorem physical_domain {q : XuGap.ActualU1FiniteSourceRequest r} (h : PhysicalList r q) :
    InDomain r q := fun j => micro_covered r (h j)

#print axioms XuGap.OriginalMeasure.covered_add
#print axioms XuGap.OriginalMeasure.covered_smul
#print axioms XuGap.OriginalMeasure.micro_covered
#print axioms XuGap.OriginalMeasure.micro_sum
#print axioms XuGap.OriginalMeasure.physical_domain

end XuGap.OriginalMeasure
