import XuGap.RemovalReading
import XuGap.RawFlags

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# All fixed exterior factors preserve the original finite law

In particular the normalized auxiliary and contact polynomials
can be applied in either direction at any rank.
-/

variable {r : XuGap.ActualU1FiniteRegulator} {W : Family r}

theorem FiniteReading.polynomial (h : FiniteReading r W) (P : Bra r.slots) :
    FiniteReading r (fun U => times P (W U)) := by
  induction P using CliffordAlgebra.right_induction with
  | algebraMap c =>
    have t (U : r.gaugeConfig) : times (algebraMap ℂ (Bra r.slots) c) (W U) = c • W U := by
      apply LinearMap.ext
      intro a
      rw [times,LinearMap.comp_apply,Algebra.algebraMap_eq_smul_one,
        map_smul,map_one,LinearMap.smul_apply,Module.End.one_apply,map_smul,LinearMap.smul_apply]
    simp only [t]
    exact h.constant c
  | add a b ih jh =>
    have t (U : r.gaugeConfig) : times (a+b) (W U) = times a (W U) + times b (W U) := by
      rw [times,times,times,map_add,LinearMap.comp_add]
    simp only [t]
    exact ih.plus jh
  | mul_ι u a ih =>
    change FiniteReading r (fun U => times (a * gen u) (W U))
    have t (U : r.gaugeConfig) :
        times (a * gen u) (W U) = (times a (W U)).comp (remove u) := by
      rw [← times_mul,times,action_gen]
    simp only [t]
    exact ih.remove_row (z := fun _ => u) (continuous_covered _ continuous_const)

theorem FiniteReading.phase (h : FiniteReading r W) :
    FiniteReading r (fun U => (W U).comp tilt) := by
  intro q d
  have t : density r (fun U => (W U).comp tilt) q =
      (fun U => (-Complex.I)^q.degree * density r W q U) := by
    funext U
    rw [density,LinearMap.comp_apply,tilt_blade,map_smul,smul_eq_mul]
    rfl
  rw [t]
  exact (h q d).scale _

variable (r)

theorem centered_reading : FiniteReading r (weighted r centeredField) :=
  (original_reading r).polynomial (contact r.geometry.n)

theorem bare_source_reading : FiniteReading r (weighted r bareSource) :=
  (original_reading r).phase

theorem centered_source_reading : FiniteReading r (weighted r centeredSource) :=
  (bare_source_reading r).polynomial (auxiliary r.geometry.n)

#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.polynomial
#print axioms XuGap.OriginalMeasure.Occupied.FiniteReading.phase
#print axioms XuGap.OriginalMeasure.Occupied.centered_reading
#print axioms XuGap.OriginalMeasure.Occupied.bare_source_reading
#print axioms XuGap.OriginalMeasure.Occupied.centered_source_reading

end XuGap.OriginalMeasure.Occupied
