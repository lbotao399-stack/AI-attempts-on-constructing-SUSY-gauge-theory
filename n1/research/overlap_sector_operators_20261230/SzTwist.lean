import VcEnd

/-!
# Conjugation by parity does not change the projected vacuum word
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorLimit
variable {T : Theory}

theorem same_twist (s : Seed T) (a : Graded T) {A : Module.End ℂ T.U.smooth}
    (p : A ∈ localPoly T) {v : T.U.smooth} (f : Fixed T v) :
    proj T (twist T A v) = proj T (A v) := by
  obtain ⟨D,q,e⟩ := dual s p
  have t : positive T (twist T A) = positive T A := by
    rw [MixedVacuum.positive,involution,add_comm]
    rfl
  apply Subtype.ext
  rw [← pos_proj s a (twist_local a p) (twist_local a q) (twist_adj e) f,
    t,pos_proj s a p q e f]

theorem mirror_projection (s : Seed T) (a : Graded T) {l : List (T.L × Test)}
    (c : CompactWord (T := T) l) :
    proj T (word T (mirror T l) T.Ω) = proj T (word T l T.Ω) := by
  rw [← twist_word a]
  exact same_twist s a (Submodule.subset_span ⟨l,c,rfl⟩) s.vacuum_trans

#print axioms SectorLimit.same_twist
#print axioms SectorLimit.mirror_projection
end SectorLimit
