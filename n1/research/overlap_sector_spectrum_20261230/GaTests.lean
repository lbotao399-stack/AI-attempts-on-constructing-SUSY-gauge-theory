import GaField
import GaAct
import GaFewer

/-!
# Conjugation preserves every old-field test
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {γ : T.L → T.L} {G : T.H ≃ₗᵢ[ℂ] T.H}

theorem preimage (s : Seed T) (h : Total T M) (m : Implements T M γ G)
    (v : T.U.smooth) : ∃ u : T.U.smooth, (v : T.H) = G (u : T.H) := by
  have k (x : E4) (w : T.H) : G.symm (T.U.trans x w) = T.U.trans x (G.symm w) := by
    apply G.injective
    rw [G.apply_symm_apply,translation s h m,G.apply_symm_apply]
  let A := G.symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact ⟨⟨_,preserves (B := A) k v⟩,(G.apply_symm_apply _).symm⟩

theorem onto (d : Fourth T M γ) {V : T.L} (a : V ∈ M) : ∃ U ∈ M, γ U = V :=
  ⟨γ (γ (γ V)),d.label _ (d.label _ (d.label _ a)),d.cycle V a⟩

theorem conjugate_single (s : Seed T) (g : Graded T) (a : Stable T M)
    (h : Total T M) (d : Fourth T M γ) (m : Implements T M γ G)
    {B : T.H →L[ℂ] T.H} (k : Single T B) : Single T (act T G B) := by
  apply (fewer s g a h _).mp
  intro V t f f' u e v _ w _
  obtain ⟨U,b,rfl⟩ := onto d t
  obtain ⟨x,q⟩ := preimage s h m v
  obtain ⟨y,j,l⟩ := strong s k x
  obtain ⟨z,o,r⟩ := (action s h d _ m).2.2.2.2 y
  rw [← transform_field s h m q b u,conjugate,l _ (field_poly T U f u),r U b f u,
    s.field_star _ _ _ e,o,q,conjugate,j]

#print axioms SectorSymmetry.preimage
#print axioms SectorSymmetry.onto
#print axioms SectorSymmetry.conjugate_single
end SectorSymmetry
