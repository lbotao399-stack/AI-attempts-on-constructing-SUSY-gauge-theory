import ActualThreeListCompressedWickValues432
import ActualGeneratedFullVector432

/-! Original Integrand(1): common determinant scalar and the output
even graph exponential multiply the entire ordered Wick polynomial.
The graph is a post-transfer output multiplication, not a new pair
inside the incoming Wick word. This is only for an admissible
invertible compressed chart; singular fibers use the undivided
exterior definition of actual determinant (2). -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open XuGap.ActualStationaryRectangularRows948
open XuGap.ActualStationaryRectangularEnds948
open XuGap.ActualWickOrderedRecords851
open XuGap.ActualGeneratedComponentIntegrated851
open XuGap.ActualWickGeneratedBase851
open scoped BigOperators Matrix
variable {F G J Z : Type*} [Fintype F] [DecidableEq F]
  [Fintype G] [DecidableEq G] [LinearOrder (EndLabel G)]
  [Fintype J] [DecidableEq J]

abbrev GraphExt (G : Type*) := ExteriorAlgebra ℂ (EndLabel G →₀ ℂ)

def graphWord (D : Matrix G G ℂ) : GraphExt G :=
  ∑ p : G,∑ h : G,D p h • openProduct (signedBasis (EndLabel G))
    [.inl p,.inr h]

/-- Finite even exponential: a nonzero kth power consumes at least k
distinct particle and k distinct hole indices. We retain all finite
degrees, not just quadratic coefficients. -/
def graphExp (D : Matrix G G ℂ) : GraphExt G :=
  ∑ k ∈ Finset.range (Fintype.card G+1), ((k.factorial:ℂ)⁻¹) • graphWord D ^ k

def actualGraphDifference (AF : Matrix J F ℂ) (B : Matrix F F ℂ)
    (AG : Matrix J G ℂ) (P : Matrix F F ℂ)
    (H : Matrix G G ℂ) (Q : Matrix J J ℂ) (C : Matrix G G ℂ) :
    Matrix G G ℂ :=
  outputGraph (compressedRows AF B AG P H Q).toRows₂ AG H - C

/-- The actual paired compression determinant, with the domain
ordered paired basis e of ran P plus ker H. The target order is the
literal augmented F_+ plus G_- orientation. -/
def compressionLambda (AF : Matrix J F ℂ) (B : Matrix F F ℂ)
    (AG : Matrix J G ℂ) (e : Matrix (F⊕G) J ℂ) : ℂ :=
  (transitionRow AF B AG * e).det

/-- Exact same chart graph and common scalar multiplication, AFTER
the complete W source. A separately normalized per-mark vacuum is
not present. Lambda is the determinant of the paired compression in
the literal source orientation, not a new independently fitted scalar. -/
def joinedCompressedOutput {n : ℕ}
    (slots : Fin n → OriginalActualThreeListArgumentMatrices948.ActualSlots F)
    (AF : Z→Matrix J F ℂ) (B : Z→Matrix F F ℂ) (AG : Z→Matrix J G ℂ)
    (P : Z→Matrix F F ℂ) (H : Z→Matrix G G ℂ) (Q : Z→Matrix J J ℂ)
    (C : Z→Matrix G G ℂ) (Pplus Pminus Jspin : Matrix F F ℂ)
    (h : ℝ) (rare : Z→Prop) (scalar : Z→ℂ) (e : Z→Matrix (F⊕G) J ℂ)
    (Iout Iin : Z→ℂ) (z : Z) : GraphExt G := by
  classical
  let W := actualCompressedWickValues slots AF B AG P H Q Pplus Pminus Jspin
    h (∅ : Finset (EndLabel G)) scalar
  exact if rare z then
    (Complex.exp (Iout z - Iin z) * compressionLambda (AF z) (B z) (AG z) (e z) * W.scalar z) •
      (graphExp (actualGraphDifference (AF z) (B z) (AG z) (P z) (H z) (Q z) (C z)) *
        generatedActualVector (W.openCoeff z) (W.pairCoeff z) W.target W.h)
    else 0

theorem actualGraphDifference_exact (AF : Matrix J F ℂ) (B : Matrix F F ℂ)
    (AG : Matrix J G ℂ) (P : Matrix F F ℂ)
    (H : Matrix G G ℂ) (Q : Matrix J J ℂ) (C : Matrix G G ℂ) :
    actualGraphDifference AF B AG P H Q C =
      -((compressedRows AF B AG P H Q).toRows₂ * AG * H) - C := rfl

/-- No new factor appears at zero output graph displacement. -/
theorem graphWord_zero : graphWord (0 : Matrix G G ℂ)=0 := by
  simp [graphWord]

#print axioms actualGraphDifference_exact
#print axioms graphWord_zero
end Step17Source.Occupied.Marked
