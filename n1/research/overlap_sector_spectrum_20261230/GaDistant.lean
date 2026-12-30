import GaObservable
import GaSecond
import GaOdd

/-!
# The distant two-point function detects the odd value
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

theorem separation : SeparationClaim := by
  intro T M γ s g h a f G m E p z q k u
  let w : T.H := (T.field T.φ k T.Ω : T.H)
  have e : (proj T w : T.H) = z T.φ T.Ω := by
    rw [proj_unique p] at q
    have r := q T.φ k T.Ω
    rw [same (v:=T.Ω) s.vacuum_trans,u,one_smul] at r
    exact r
  have odd := (odd_moments s h a f G m E p z q).2.2.1 1 ⟨0,rfl⟩
  rw [pow_one] at odd
  refine ⟨?_,?_,?_⟩
  · exact (test_proj s.vacuum_trans w).symm.trans
      ((congrArg (fun x => ⟪(T.Ω : T.H),x⟫_ℂ) e).trans odd)
  · rw [detect s (SectorValue.corner_value s g p q T.φ),sq_pos_iff,norm_ne_zero_iff]
  · intro ι F X r
    have b := move_limit T w w r
    have y : ⟪w,(proj T w : T.H)⟫_ℂ = ((‖z T.φ T.Ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [← proj_test (fixed_proj (T := T) w) w,e,inner_self_eq_norm_sq_to_K]
      simp
    rw [y] at b
    exact b

#print axioms SectorSymmetry.separation
end SectorSymmetry
