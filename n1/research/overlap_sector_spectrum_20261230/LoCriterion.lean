import LoSmallShift
import LoSmallReads
import LoSmallFamily
import LoQuadratic

/-!
# Equivalent scalar tests for a total family of analytic words
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory LorentzGerm LorentzRaw
namespace LorentzScalar
variable {T : Theory} {W : Type} {P : Words T W} {K : ℝ → T.H →L[ℂ] T.H}
variable {D : Set W}

theorem from_smooth (m : Motions P) (f : Functional P K) (d : SmoothCore P D) :
    Core P D := by
  refine ⟨d.total,d.positive,d.local_turn,?_,d.test⟩
  intro w j
  apply twice m f _ _ (d.smooth w j)
  filter_upwards [d.local_turn w j] with s hs
  exact d.positive _ hs

theorem from_total (m : Motions P) (f : Functional P K) (d : Total P) :
    SmoothCore P {w | Small P w} := by
  refine ⟨d,fun _ i => i.1,fun _ i => open_orbit m i,fun _ i => smooth_diagonals f i,?_⟩
  intro v w i j
  exact match_test f i.1 j

theorem criterion : Criterion := by
  intro T W K P m f
  constructor
  · exact ⟨fun h => ⟨_,from_smooth m f (from_total m f h)⟩,fun ⟨_,d⟩ => (small m f d).2⟩
  · exact ⟨fun h => ⟨_,from_total m f h⟩,fun ⟨_,d⟩ => (small m f (from_smooth m f d)).2⟩

#print axioms LorentzScalar.from_smooth
#print axioms LorentzScalar.from_total
#print axioms LorentzScalar.criterion
end LorentzScalar
