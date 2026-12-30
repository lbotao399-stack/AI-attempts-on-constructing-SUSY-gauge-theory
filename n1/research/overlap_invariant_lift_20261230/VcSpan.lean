import AmFinal

/-!
# Local vectors with their Hilbert subspace norm
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum
namespace VacuumCorner
variable {T : Theory}


def embed (T : Theory) : T.localVectors →L[ℂ] T.H :=
  T.U.smooth.subtypeL.comp T.localVectors.subtypeL

theorem dense (s : Seed T) : DenseRange (embed T) := by
  have h : Set.range (embed T) = T.U.smooth.subtype '' (T.localVectors : Set T.U.smooth) := by
    ext v
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨_,u.2,rfl⟩
    · rintro ⟨u,h,rfl⟩
      exact ⟨⟨u,h⟩,rfl⟩
  intro v
  rw [h]
  exact s.total v

theorem embed_norm (T : Theory) (x : T.localVectors) : ‖embed T x‖ = ‖x‖ := rfl

def chooseWord (T : Theory) (v : T.localVectors) : Module.End ℂ T.U.smooth :=
  ((vector_iff _).mp v.2).choose

theorem choose_mem (T : Theory) (v : T.localVectors) :
    chooseWord T v ∈ localPoly T := ((vector_iff _).mp v.2).choose_spec.1

theorem choose_act (T : Theory) (v : T.localVectors) :
    chooseWord T v T.Ω = v.val := ((vector_iff _).mp v.2).choose_spec.2

#print axioms VacuumCorner.embed
#print axioms VacuumCorner.dense
#print axioms VacuumCorner.embed_norm
#print axioms VacuumCorner.chooseWord
#print axioms VacuumCorner.choose_mem
#print axioms VacuumCorner.choose_act
end VacuumCorner
