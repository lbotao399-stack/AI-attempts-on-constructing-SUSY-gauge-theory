import CyMomentClaim
import CyCoordinates

/-!
# Linearity holds at every character, including the exceptional null sets
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open DominatedState SectorSpectrum SectorValue ChiralValues
namespace CyclicSpectrum
variable {T : Theory}

theorem linear_values (s : Seed T) {X : Type} [TopologicalSpace X] [CompactSpace X]
    {S : StarSubalgebra ℂ (T.H →L[ℂ] T.H)}
    (g : S ≃⋆ₐ[ℂ] C(X,ℂ)) (b : AlgebraOf T S) (i : Isometry g)
    {z : T.L →ₗ[ℂ] (T.H →L[ℂ] T.H)} {φ : T.L → X → ℂ}
    (k : Implements T g z φ) : ContinuousValues T z φ := by
  choose B l j e using k
  have read (V : T.L) : (B V).val T.Ω = z V T.Ω := (l V).2 T.Ω s.vacuum_trans
  have sep (A D : S) (a : A.val T.Ω = D.val T.Ω) : A = D :=
    Subtype.ext (MixedVacuum.separating s _ _ ((b _).mp A.2) ((b _).mp D.2) a)
  let L : T.L →ₗ[ℂ] S :=
    { toFun := B
      map_add' := by
        intro V W
        apply sep
        change (B (V + W)).val T.Ω = (B V).val T.Ω + (B W).val T.Ω
        rw [read,read,read,map_add]
        rfl
      map_smul' := by
        intro c V
        apply sep
        change (B (c • V)).val T.Ω = c • (B V).val T.Ω
        rw [read,read,map_smul]
        rfl }
  let G : S →ₗ[ℂ] C(X,ℂ) :=
    { toFun := g
      map_add' := map_add g
      map_smul' := map_smul g }
  refine ⟨G.comp L,e,?_,?_⟩
  · intro V
    rw [funext (e V)]
    exact (g (B V)).continuous
  · intro V x
    rw [e]
    have r : ‖g (B V)‖ = ‖B V‖ := i.norm_map_of_map_zero (map_zero g) _
    exact ((g (B V)).norm_coe_le_norm x).trans (r.trans (j V)).le

#print axioms CyclicSpectrum.linear_values
end CyclicSpectrum
