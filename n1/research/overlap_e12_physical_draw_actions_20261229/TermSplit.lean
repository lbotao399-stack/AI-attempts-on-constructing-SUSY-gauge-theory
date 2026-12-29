import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity


noncomputable section
namespace Overlap.PhysicalDraw
set_option maxHeartbeats 1000000

variable {E : Type*} [AddCommGroup E]

/-- The raw derivative is a difference on the original coefficient space. -/
def weakDraw (P e w : E) : E := P - e - w

/-- Each finite change is applied to the same integrated coefficient. -/
def completed (P e w nu B A K : E) : E :=
  weakDraw P e w + (nu-P) + (B-nu) - (A - (e+w)) + K

theorem accounting (P e w nu B A K : E) :
    completed P e w nu B A K + A = B + K := by
  unfold completed weakDraw
  abel

theorem remainder (P e w nu B A K : E) :
    completed P e w nu B A K - B = K - A := by
  unfold completed weakDraw
  abel

theorem absent_raw (e w : E) : weakDraw (e+w) e w = 0 := by
  unfold weakDraw
  abel

theorem unit_forces (P e w nu A K : E)
    (hc : completed P e w nu 0 A K = 0) : K = A := by
  have t := remainder P e w nu 0 A K
  rw [hc, sub_zero] at t
  exact sub_eq_zero.mp t.symm

theorem unit_obstruction (P e w nu A : E) (ha : A ≠ 0) :
    completed P e w nu 0 A 0 ≠ 0 :=
  fun hc => ha (unit_forces P e w nu A 0 hc).symm

theorem disjoint_sum (P R e f w z : E) :
    weakDraw (P+R) (e+f) (w+z) = weakDraw P e w + weakDraw R f z := by
  unfold weakDraw
  abel

variable {V : Type*} [NormedAddCommGroup V]

theorem compare (P e w nu B A K : V) (ε : ℝ) (h : ‖A-K‖ ≤ ε) :
    ‖completed P e w nu B A K - B‖ ≤ ε := by
  rwa [remainder, norm_sub_rev]

theorem transferred (P e w nu B A K c : V) (ε δ : ℝ)
    (h : ‖A-K‖ ≤ ε) (k : ‖B-c‖ ≤ δ) :
    ‖completed P e w nu B A K - c‖ ≤ ε + δ := by
  rw [← sub_add_sub_cancel (completed P e w nu B A K) B c]
  exact (norm_add_le _ _).trans (add_le_add (compare P e w nu B A K ε h) k)

#print axioms Overlap.PhysicalDraw.weakDraw
#print axioms Overlap.PhysicalDraw.completed
#print axioms Overlap.PhysicalDraw.accounting
#print axioms Overlap.PhysicalDraw.remainder
#print axioms Overlap.PhysicalDraw.absent_raw
#print axioms Overlap.PhysicalDraw.unit_forces
#print axioms Overlap.PhysicalDraw.unit_obstruction
#print axioms Overlap.PhysicalDraw.disjoint_sum
#print axioms Overlap.PhysicalDraw.compare
#print axioms Overlap.PhysicalDraw.transferred

end Overlap.PhysicalDraw
