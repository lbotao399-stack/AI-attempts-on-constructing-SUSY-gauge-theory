import VcExtension
import VcDescend

/-!
# Realize a lifted rule on the original Hilbert space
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

theorem realize (s : Seed T) {b : T.U.smooth} {r : ℝ} (rp : 0 ≤ r) (k : Estimate T b r) :
    ∃ B : T.H →L[ℂ] T.H, ‖B‖ ≤ r ∧ ∀ A ∈ localPoly T,
      B (A T.Ω : T.H) = (A b : T.H) := by
  have h : ∀ x, ‖onSpan k x‖ ≤ r * ‖x‖ := by
    intro x
    have d := k _ (choose_mem T x)
    rw [choose_act] at d
    exact d
  obtain ⟨B,l,u⟩ := extend_map (embed T) (dense s) (embed_norm T) (onSpan k) rp h
  refine ⟨B,l,?_⟩
  intro A p
  let v : T.localVectors := ⟨A T.Ω,(vector_iff _).mpr ⟨A,p,rfl⟩⟩
  exact (u v).trans (congrArg Subtype.val (descend k (choose_mem T v) p (choose_act T v)))

#print axioms VacuumCorner.realize
end VacuumCorner
