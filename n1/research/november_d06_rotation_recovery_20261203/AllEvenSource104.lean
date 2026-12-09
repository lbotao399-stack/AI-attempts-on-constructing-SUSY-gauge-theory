import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

/-! Algebra for the all-even Wilson-source gauge representation.
     No claim of Lean formalization of spin-seam sewing or physical estimates. -/
namespace AllEvenSource104

/-- Noncommutative recurrence for the finite geometric inverse. Right
orientation retained, prior partial sum and current power hypotheses explicit. -/
theorem geometricStep {A : Type*} [Ring A] (q s t p : A)
    (h : q*s=1-p) (hqt : q=1-t) :
    q*(s+p)=1-t*p := by
  rw [mul_add,h,hqt]
  noncomm_ring

/-- The block-diagonal and mixed factors cancel before the estimate.
The commuting scalars can be complex. -/
theorem exactWickResidual {A : Type*} [CommRing A]
    (u u₀ v v₀ w : A) :
    (u*v+w)-u₀*v-u*v₀+u₀*v₀ = (u-u₀)*(v-v₀)+w := by ring

/-- Four-slot Pfaffian with two adjacent two-slot words: identify
the internal product and the two crossings with their actual signs. -/
theorem fourSlot {A : Type*} [CommRing A] (a b c d e f : A) :
    (a*f-b*e+c*d) - a*f = -b*e+c*d := by ring

/-- Any pairing of an odd subset requires a cross-cut pair. -/
theorem oddPocket {n j c : ℕ} (h : 2*n+1=2*j+c) :
    0<c := by omega

/-- In a full matching, an even block has an even number of cross slots. -/
theorem parityOfCrossings {j n c : ℕ} (h : 2*n=2*j+c) :
    ∃ l : ℕ, c=2*l := by exact ⟨n-j,by omega⟩

/-- A common gap mask pays only its stated inverse Laplace weight. -/
theorem inverseDamping (u w δ : ℝ) (hu : 0<u) (hw : u*w≤δ) :
    w≤δ/u := by
  apply (le_div_iff₀ hu).2
  simpa [mul_comm] using hw

#print axioms geometricStep
#print axioms exactWickResidual
#print axioms fourSlot
#print axioms oddPocket
#print axioms parityOfCrossings
#print axioms inverseDamping
end AllEvenSource104
