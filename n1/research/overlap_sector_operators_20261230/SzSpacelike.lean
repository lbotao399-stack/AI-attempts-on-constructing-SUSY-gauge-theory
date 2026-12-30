import SzLocal
import SzExtend

/-!
# Spacelike convergence on the full common domain
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory} {ι : Type} {F : Filter ι} {X : ι → E4}

theorem weak_limit (s : Seed T) (a : Graded T)
    (h : Tendsto (fun i => √(spaceSq (X i)) - |X i 0|) F atTop)
    {E : T.H → T.U.smooth} (e : Projection T E)
    {A : Module.End ℂ T.U.smooth} (p : A ∈ localPoly T)
    {Z : T.H →L[ℂ] T.H} (q : LiftFor T E A Z) (v : T.U.smooth) (w : T.H) :
    Tendsto (fun i => ⟪w,(shifted T A (X i) v : T.H)⟫_ℂ) F (𝓝 ⟪w,Z (v : T.H)⟫_ℂ) := by
  obtain ⟨D,_,d⟩ := dual s p
  exact extend_both s d (fun u r z _ => local_limit s a h e p q u r z) v w

theorem spacelike : SpacelikeLimit := by
  intro T s a E e A p
  obtain ⟨Z,q⟩ := lift_exists s a e p
  refine ⟨Z,⟨q,?_⟩,fun Y y => lift_only s y.1 q⟩
  intro ι F X h v w
  exact weak_limit s a h e p q v w

#print axioms SectorLimit.weak_limit
#print axioms SectorLimit.spacelike
end SectorLimit
