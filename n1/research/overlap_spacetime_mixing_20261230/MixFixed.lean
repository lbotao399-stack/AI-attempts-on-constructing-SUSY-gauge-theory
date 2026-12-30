import MixClaim
import MixChain
import GoT.Lib.Smear

/-!
# Invariant rays generate the full group of translations
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT
namespace SpacetimeMixing

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def Fixed (U : PoincareRep H) (z : H) (x : E4) : Prop :=
  ∀ t : ℝ, U.trans (t • x) z = z

theorem rescale {U : PoincareRep H} {z : H} {x : E4} {s : ℝ} (p : s ≠ 0)
    (a : Fixed U z (s • x)) : Fixed U z x := by
  intro t
  simpa [smul_smul,div_mul_cancel₀ t p] using a (t / s)

theorem all_trans {U : PoincareRep H} {z : H}
    (a : ∀ i, Fixed U z (axis i)) (x : E4) : U.trans x z = z := by
  rw [split x,Fin.sum_univ_four]
  simp only [U.trans_add]
  rw [a _ _,a _ _,a _ _,a _ _]

#print axioms SpacetimeMixing.Fixed
#print axioms SpacetimeMixing.rescale
#print axioms SpacetimeMixing.all_trans
end SpacetimeMixing
