import XuGap.DeletionRule
import XuGap.CenteredFields

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Exact deletion kernels in both orders

The centered operator DX contracts against (1−D)C⁻¹. The raw
physical equation has the local inverse-charge kernel. Changing
from source to field order reverses each deletion sign.
-/

variable {I : Type} [Fintype I] {u z : Test I} {V : Ket I}

theorem Deletes.tilted (h : Deletes V u z) : Deletes (V.comp tilt) u (-z) := by
  intro a
  rw [LinearMap.comp_apply,tilt_raw,map_smul,h,LinearMap.comp_apply,tilt_remove,
    map_neg (remove (I := I)),LinearMap.neg_apply,map_smul,map_neg]
  simp only [smul_eq_mul,neg_mul,mul_neg,neg_neg]

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ}

theorem bare_equation (ha : gaugeDensity β U ≠ 0) (z : Test (Slot n)) :
    Deletes (original U) (z ᵥ* (charge * overlap U)) (-z) := by
  intro a
  rw [map_neg (remove (I := Slot n)),LinearMap.neg_apply,map_neg,neg_neg,original_remove ha]

theorem bare_source_equation (ha : gaugeDensity β U ≠ 0) (z : Test (Slot n)) :
    Deletes (bareSource U) (z ᵥ* (charge * overlap U)) z := by
  have h := (bare_equation ha z).tilted
  rwa [neg_neg] at h

theorem center_equation (ha : gaugeDensity β U ≠ 0) (f : Test (Slot n)) :
    Deletes (centeredField U) (f ᵥ* overlap U) (f ᵥ* ((1-overlap U)*charge)) := by
  intro a
  rw [centeredField,times,LinearMap.comp_apply,LinearMap.comp_apply,
    contact_move,annihilator ha,contact_shear.contract]

theorem dx_deletion (ha : gaugeDensity β U ≠ 0) (f : Test (Slot n)) :
    Deletes (centeredSource U) (f ᵥ* overlap U) (f ᵥ* ((1-overlap U)*(-charge))) := by
  rw [centered_phase,mul_neg,Matrix.vecMul_neg]
  exact (center_equation ha f).tilted

theorem physical_deletion (r : XuGap.ActualU1FiniteRegulator) (G : r.gaugeConfig)
    (h : gaugeDensity r.beta G ≠ 0) (g : r.slots → ℂ) :
    Deletes (original G) (r.physicalEquationRow G g) (-eqDual r g) := by
  rw [← dual_equation,majoranaMatrix,massive_zero]
  exact bare_equation h _

#print axioms XuGap.OriginalMeasure.Occupied.Deletes.tilted
#print axioms XuGap.OriginalMeasure.Occupied.bare_equation
#print axioms XuGap.OriginalMeasure.Occupied.bare_source_equation
#print axioms XuGap.OriginalMeasure.Occupied.center_equation
#print axioms XuGap.OriginalMeasure.Occupied.dx_deletion
#print axioms XuGap.OriginalMeasure.Occupied.physical_deletion

end XuGap.OriginalMeasure.Occupied
