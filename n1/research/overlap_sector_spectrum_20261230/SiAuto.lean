import SiClaim
import GaEnd

/-!
# Conjugation restricted to the supplied full algebra
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
open SectorSymmetry SectorSpectrum SectorValue
namespace SectorSign
variable {T : Theory}

variable {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    {M : Submodule ℂ T.L} {γ : T.L → T.L} {G : T.H ≃ₗᵢ[ℂ] T.H}

open SectorSymmetry

theorem restrict_action (b : AlgebraOf T S) (s : Seed T) (a : Graded T)
    (u : Stable T M) (h : Total T M) (d : Fourth T M γ) (m : Implements T M γ G) :
    ∃ α : S ≃⋆ₐ[ℂ] S, ∀ B : S, (α B).val = SectorSymmetry.act T G B.val := by
  have k (B : T.H →L[ℂ] T.H) : SectorSymmetry.act T G B ∈ S ↔ B ∈ S :=
    (b _).trans ((normalize s a u h d G m B).1.trans (b B).symm)
  let F : S → S := fun B => ⟨_,(k _).mpr B.2⟩
  have y := automorphism (T := T) G
  have j : Function.Bijective F := by
    constructor
    · intro B C e
      exact Subtype.ext (y.1.1 (congrArg Subtype.val e))
    · intro B
      obtain ⟨C,r⟩ := y.1.2 B.val
      exact ⟨⟨C,(k C).mp (r.symm ▸ B.2)⟩,Subtype.ext r⟩
  let α : S ≃⋆ₐ[ℂ] S :=
    { Equiv.ofBijective F j with
      map_mul' := fun B C => Subtype.ext (act_mul T G B.val C.val)
      map_add' := fun B C => Subtype.ext (y.2.2 B.val C.val 0).1
      map_star' := fun B => Subtype.ext (star_act T G B.val)
      map_smul' := fun c B => Subtype.ext (y.2.2 B.val B.val c).2.1 }
  exact ⟨α,fun _ => rfl⟩

#print axioms SectorSign.restrict_action
end SectorSign
