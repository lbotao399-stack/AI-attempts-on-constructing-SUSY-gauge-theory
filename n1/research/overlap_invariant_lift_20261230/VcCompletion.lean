import VcDenseEqual
import VcRealize
import VcLiftUnique

/-!
# A lift of the compressed commutant with the same operator norm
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

theorem isometry_of_bound (s : Seed T) (k : Corner T z)
    (e : Estimate T (act k T.Ω) ‖z‖) :
    ∃! B : T.H →L[ℂ] T.H, Lifts T z B ∧ ‖B‖ = ‖z‖ ∧
      ∃ b : T.U.smooth, (b : T.H) = z T.Ω ∧
        ∀ A ∈ localPoly T, B (A T.Ω : T.H) = (A b : T.H) := by
  obtain ⟨B,h,m⟩ := realize s (norm_nonneg _) e
  have j : Single T B := of_action s ⟨act k T.Ω,k.1 _,m⟩
  have l := recovery s k j m
  exact ⟨B,⟨l,le_antisymm h (lower k l),act k T.Ω,rfl,m⟩,
    fun _ a => lift_unique s a.1 l⟩

#print axioms VacuumCorner.isometry_of_bound
end VacuumCorner
