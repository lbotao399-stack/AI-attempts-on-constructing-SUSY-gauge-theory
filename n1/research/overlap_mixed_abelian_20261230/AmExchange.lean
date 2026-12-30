import AmPaired
import AmEvenLimit
import AmOddZero

/-!
# Commuting compressions without an assumption on invariant multiplicity
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
namespace MixedVacuum
variable {T : Theory}

variable {X Y A D : Module.End ℂ T.U.smooth}
variable {B C : T.H →L[ℂ] T.H}

theorem exchange (s : Seed T) (a : Graded T)
    (p : X ∈ localPoly T) (r : Y ∈ localPoly T) (e : IsAdj X Y)
    (q : A ∈ localPoly T) (d : IsAdj A D)
    {w u : T.U.smooth} (hw : Fixed T w) (hu : Fixed T u) :
    ⟪(proj T (Y w) : T.H),(A u : T.H)⟫_ℂ =
    ⟪(D w : T.H),(proj T (X u) : T.H)⟫_ℂ := by
  have k := even_limit s a (pos_mem a p) (positive_adj e) (positive_twist T X) q d hw hu
  rw [pos_proj s a r p e.symm hw,pos_proj s a p r e hu] at k
  exact k

theorem commute_proj (s : Seed T) (a : Graded T)
    (p : X ∈ localPoly T) (q : A ∈ localPoly T)
    {u : T.U.smooth} (hu : Fixed T u) :
    proj T (X (proj T (A u))) = proj T (A (proj T (X u))) := by
  obtain ⟨Y,r,e⟩ := dual s p
  obtain ⟨D,_,d⟩ := dual s q
  apply Subtype.ext
  apply fixed_eq (fixed_proj _) (fixed_proj _)
  intro w hw
  let v : T.U.smooth := ⟨w,smooth_fixed hw⟩
  have hv : Fixed T v := hw
  have k := exchange s a p r e q d hv hu
  rw [test_proj hw,test_proj hw]
  change ⟪(v : T.H),_⟫_ℂ = ⟪(v : T.H),_⟫_ℂ
  rw [e,d]
  exact (proj_test (T := T) (fixed_proj (T := T) (A u)) (Y v)).symm.trans
    ((test_proj (T := T) (fixed_proj (T := T) (Y v)) (A u)).trans k)

#print axioms MixedVacuum.exchange
#print axioms MixedVacuum.commute_proj
end MixedVacuum
