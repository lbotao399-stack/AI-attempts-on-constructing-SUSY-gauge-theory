import SiClaim
import GaEnd

/-!
# Linearity and uniqueness of the coordinate map for all field values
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

theorem fields : FieldClaim := by
  intro T X t S g b s a E p z q
  have l (V : T.L) : ∃ B : S, Lifts T (z V) B.val := by
    obtain ⟨B,⟨m,_⟩,_⟩ := (SectorValue.algebra s a E p z q V).2.2.2
    exact ⟨⟨B,(b B).mpr m.1⟩,m⟩
  choose B m using l
  have add (V W : T.L) : B (V + W) = B V + B W := by
    apply Subtype.ext
    apply lift_unique s (m _)
    refine ⟨(b _).mp (B V + B W).2,fun v k => ?_⟩
    change (B V).val v + (B W).val v = _
    rw [map_add,ContinuousLinearMap.add_apply,(m _).2 _ k,(m _).2 _ k]
  have smul (c : ℂ) (V : T.L) : B (c • V) = c • B V := by
    apply Subtype.ext
    apply lift_unique s (m _)
    refine ⟨(b _).mp (c • B V).2,fun v k => ?_⟩
    change c • (B V).val v = _
    rw [map_smul,ContinuousLinearMap.smul_apply,(m _).2 _ k]
  let ρ : T.L →ₗ[ℂ] C(X,ℂ) :=
    { toFun := fun V => g (B V)
      map_add' := fun V W => by rw [add]; exact g.toRingEquiv.map_add' _ _
      map_smul' := fun c V => by rw [smul]; exact g.map_smul' _ _ }
  have j : FieldMap T g z ρ := by
    intro V
    change Lifts T (z V) (g.symm (g (B V))).val
    rw [g.symm_apply_apply]
    exact m V
  refine ⟨ρ,j,fun ρ' y => ?_⟩
  apply LinearMap.ext
  intro V
  exact g.symm.injective (Subtype.ext (lift_unique s (y V) (j V)))

#print axioms SectorSign.fields
end SectorSign
