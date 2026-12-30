import VcInduction
import VcRealize

/-!
# Recover the sharp constant by scaling a contraction
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}

variable {z y B C : T.H →L[ℂ] T.H}
variable {A D X Y : Module.End ℂ T.U.smooth}

theorem estimate (s : Seed T) (k : Corner T z) : Estimate T (act k T.Ω) ‖z‖ := by
  intro A p
  by_cases g : z = 0
  · subst z
    have t : act k T.Ω = 0 := Subtype.ext rfl
    simp [t]
  have h : 0 < ‖z‖ := norm_pos_iff.mpr g
  let c : ℂ := (‖z‖ : ℂ)⁻¹
  have l : ‖c‖ = ‖z‖⁻¹ := by simp [c]
  have q : ‖c • z‖ ≤ 1 := by rw [norm_smul,l,inv_mul_cancel₀ h.ne']
  have u := contraction s (smul_corner k c) q p
  have a : act (smul_corner k c) T.Ω = c • act k T.Ω := Subtype.ext rfl
  rw [a,map_smul,Submodule.coe_smul_of_tower,norm_smul,l] at u
  exact (inv_mul_le_iff₀ h).mp u

#print axioms VacuumCorner.estimate
end VacuumCorner
