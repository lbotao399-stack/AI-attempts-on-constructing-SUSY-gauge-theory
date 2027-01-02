import ExactContacts.NativeResponse
import Regularity.CapBox

/-!
# The continuum lower bound for the given physical test functions
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

open scoped ComplexOrder

def folded (d : ℝ) (f : GoT.Test) := Regularity.asProfile (cell_continuous d f)

omit [NeZero n] in
theorem folded_sample (d : ℝ) (f : GoT.Test) (x : Site n) :
    sampleBox n (folded d f) x = cell d f (unitSite x) := rfl

theorem folded_active {d : ℝ} (u : 0 < d) {f : GoT.Test} (p : ∀ x, 0 ≤ f x)
    (a : tsupport f ⊆ cube d) (b : f ≠ 0) : Regularity.active (folded d f) := by
  obtain ⟨x,h,z⟩ := active_cell p u a b
  exact ⟨fun y => cell_nonneg p _ _,⟨x,h⟩,z⟩

theorem folded_lower {d : ℝ} (u : 0 < d) {f g : GoT.Test} (t : Profiles d f g)
    (a : f ≠ 0) (b : g ≠ 0) :
    ∃ R, Regularity.commonLower (folded d f) (folded d g) R :=
  Regularity.simultaneous_lower (folded_active u t.left (t.sep.1 f (by simp)).2 a)
    (folded_active u t.right (t.sep.1 g (by simp)).2 b)

variable {R : ℝ}

theorem fixed_floor {h k : C(UnitBox,ℝ)} (w : Regularity.commonLower h k R)
    (p : PatchChoice) : ∃ x y, FixedLines p.s x y ∧ R < (continuumPair h k x y).re := by
  obtain ⟨x,y,j⟩ := lines_exist p.s
  obtain ⟨v,b,e⟩ := (w.2 p.s).1
  refine ⟨x,y,j,?_⟩
  rw [e x y j,Complex.ofReal_re]
  linarith only [b,w.1]

end ExactContacts.Marked
