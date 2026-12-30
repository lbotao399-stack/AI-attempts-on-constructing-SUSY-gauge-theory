import AmProject
import MixEscape

/-!
# Escaping translations tend weakly to the full invariant projection
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {ι : Type} {F : Filter ι} {X : ι → E4}

theorem move_limit (T : Theory) (v w : T.H) (h : Tendsto (fun i => ‖X i‖) F atTop) :
    Tendsto (fun i => ⟪w,T.U.trans (X i) v⟫_ℂ) F (𝓝 ⟪w,(proj T v : T.H)⟫_ℂ) := by
  apply (tendsto_iff_ultrafilter _ _ _).mpr
  intro f hf
  have d := h.mono_left hf
  obtain ⟨x,x0,b⟩ := direction f d
  obtain ⟨z,a⟩ := orbit_cluster T.U f X v
  have c := reach_all T.U z x0 (first_ray T.U v z a (tendsto_inv_atTop_zero.comp d) b)
  have m : z = (proj T v : T.H) := by
    apply fixed_eq (T := T) c (fixed_proj v)
    intro u hu
    rw [test_proj hu]
    have l := a u
    have k (x : E4) : T.U.trans x u = u := hu x
    simp only [Smear.trans_neg_inner,k] at l
    have d1 : ⟪z,u⟫_ℂ = ⟪v,u⟫_ℂ := tendsto_nhds_unique l tendsto_const_nhds
    simpa only [inner_conj_symm] using congrArg conj d1
  simpa [m] using (a w).star

#print axioms MixedVacuum.move_limit
end MixedVacuum
