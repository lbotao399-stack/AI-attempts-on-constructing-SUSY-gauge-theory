import SeaRoots.Law

/-! The adjoint rotation on rows and its action on the centered price. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoots

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows

variable {n : ℕ}

def pull (g : Frames n) (f : Row n) : Row n := f ᵥ* star (frame g)

def pairing (A : Op n) (f w : Row n) := f ⬝ᵥ A *ᵥ star w

theorem back (g : Frames n) (f : Row n) : pull g f ᵥ* frame g = f := by
  rw [pull,Matrix.vecMul_vecMul,cancel_left,Matrix.vecMul_one]

theorem pull_by (g : Frames n) {f w : Row n} (h : w ᵥ* frame g = f) : w = pull g f := by
  rw [← h,pull,Matrix.vecMul_vecMul,cancel_right,Matrix.vecMul_one]

theorem pull_add (g : Frames n) (f w : Row n) :
    pull g (f+w) = pull g f + pull g w := Matrix.add_vecMul ..

theorem pull_sub (g : Frames n) (f w : Row n) :
    pull g (f-w) = pull g f - pull g w := Matrix.sub_vecMul ..

theorem pull_neg (g : Frames n) (f : Row n) :
    pull g (-f) = -pull g f := Matrix.neg_vecMul ..

theorem pair_turn (g : Frames n) (A : Op n) (f w : Row n) :
    pairing (turn g A) (pull g f) (pull g w) = pairing A f w := by
  change pull g f ⬝ᵥ (frame g * A * star (frame g)) *ᵥ star (pull g w) = _
  have aux : star (frame g) *ᵥ star (pull g w) = star w := by
    have a := congrArg star (back g w)
    rw [Matrix.star_vecMul,← Matrix.star_eq_conjTranspose] at a
    exact a
  rw [← Matrix.mulVec_mulVec,aux,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,back]
  rfl

variable [NeZero n]

theorem price_pair (U : Config n) (m : ℝ) (f : Row n) :
    power U m f = (pairing (center U m) f f).re := by
  rw [power,EuclideanSpace.inner_eq_star_dotProduct]
  change ((center U m *ᵥ star f) ⬝ᵥ star (star f)).re = _
  rw [star_star,dotProduct_comm]
  rfl

theorem rotated_price (g : Frames n) {β m : ℝ} {U : Config n} (h : Active β U m)
    (f : Row n) : power (gauge g U) m (pull g f) = power U m f := by
  rw [price_pair,← turn_center g h,pair_turn,← price_pair]

#print axioms XuGap.SeaRoots.pull
#print axioms XuGap.SeaRoots.pairing
#print axioms XuGap.SeaRoots.back
#print axioms XuGap.SeaRoots.pull_by
#print axioms XuGap.SeaRoots.pull_add
#print axioms XuGap.SeaRoots.pull_sub
#print axioms XuGap.SeaRoots.pull_neg
#print axioms XuGap.SeaRoots.pair_turn
#print axioms XuGap.SeaRoots.price_pair
#print axioms XuGap.SeaRoots.rotated_price

end XuGap.SeaRoots
