import GaSelection

/-!
# The restricted theory inherits the mixed-vacuum hypotheses
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant
open MixedVacuum VacuumCorner
namespace SectorSymmetry
variable {T : Theory}

variable {M : Submodule ℂ T.L} {P : Module.End ℂ T.L}

theorem selected_seed (p : Retraction T M P) (s : Seed T) (a : Stable T M) (h : Total T M) :
    Seed (selected T P) := by
  refine ⟨s.spectrum,s.vacuum_trans,?_,fun V => s.field_trans (P V),?_⟩
  · intro V f g c v w
    change ⟪w.val,(T.field (P V) f v : T.H)⟫_ℂ =
      ⟪(T.field (P (T.star (P V))) g w : T.H),v.val⟫_ℂ
    rw [p.fixes _ (a.star _ (p.range _)),s.field_star _ _ _ c]
  · change LocalCore.Total T.U (selected T P).localVectors
    rw [selected_space p]
    exact total_old h

theorem selected_graded (p : Retraction T M P) (g : Graded T) :
    Graded (selected T P) := by
  constructor
  · intro V f v
    change T.U.lor (-1) (T.field (P V) f v) =
      (T.field (P (T.par V)) f ⟨T.U.lor (-1) v.val,PoincareRep.lor_mem v.2 (-1)⟩ : T.H)
    rw [p.parity,g.rotate]
  · intro V W e
    apply g.local_even (P V) (P W)
    rw [← p.parity]
    exact congrArg P e
  · intro V W e u
    apply g.local_odd (P V) (P W)
    · rw [← p.parity]
      exact (congrArg P e).trans (map_neg P _)
    · rw [← p.parity]
      exact (congrArg P u).trans (map_neg P _)

theorem selected_test (p : Retraction T M P) (a : Stable T M)
    {B : T.H →L[ℂ] T.H} (k : Tests T M B) : Single (selected T P) B := by
  intro V f g c e v u w r
  rw [selected_space p] at u r
  change ⟪w.val,B (T.field (P V) f v : T.H)⟫_ℂ =
    ⟪(T.field (P (T.star (P V))) g w : T.H),B v.val⟫_ℂ
  rw [p.fixes _ (a.star _ (p.range _))]
  exact k _ (p.range _) _ _ c e v u w r

#print axioms SectorSymmetry.selected_seed
#print axioms SectorSymmetry.selected_graded
#print axioms SectorSymmetry.selected_test
end SectorSymmetry
