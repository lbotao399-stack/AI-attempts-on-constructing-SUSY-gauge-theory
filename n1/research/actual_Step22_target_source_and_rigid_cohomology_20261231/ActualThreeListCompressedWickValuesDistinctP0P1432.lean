import ActualThreeListCompressedWickValues432

/-! Direct W computation from the SAME actual compressed K,T rows.
Each open occurrence is an ordered product of actual rectangular
matrix factors with the literal intermediate labels. The output
bank distinguishes formal particle and hole generators even when
their evaluated projected physical vectors are linearly dependent.
No singular fine physical inverse. P0 belongs only to compression; P1 only to incoming arguments. Source-only candidate, not yet elaborated. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualStationaryRectangularRows948
open XuGap.ActualStationaryRectangularEnds948
open XuGap.ActualGeneratedComponentIntegrated851
open XuGap.ActualRecordPathAssignments851
open scoped BigOperators Matrix
variable {F G J Z : Type*}
  [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] [LinearOrder G]
  [Fintype J] [DecidableEq J]

/-- All three lists on ONE selected history. The supplied chart matrices
are literal occupied source matrices; Q is the same compressed inverse
used by native actual_KT_identities. scalar is the actual complete
branch coefficient and common scalar price, not an extra vacuum. -/
def actualCompressedWickValuesDistinctP0P1 {n : ℕ} [LinearOrder (EndLabel G)]
    (slots : Fin n → ActualSlots F)
    (AF : Z→Matrix J F ℂ) (B : Z→Matrix F F ℂ)
    (AG : Z→Matrix J G ℂ) (P0 P1 : Z→Matrix F F ℂ)
    (H : Z→Matrix G G ℂ) (Q : Z→Matrix J J ℂ)
    (Pplus Pminus Jspin : Matrix F F ℂ)
    (h : ℝ) (out : Finset (EndLabel G)) (scalar : Z→ℂ) :
    ActualWickValues (Z:=Z) (Out:=EndLabel G)
      (O:=fun _ : Fin n=>OpenPath F G J)
      (PT:=fun _ _ : Fin n=>PairPath F) (SK:=Fin n) where
  key := Function.Embedding.refl _
  openCoeff z i p :=
    let R := compressedRows (AF z) (B z) (AG z) (P0 z) (H z) (Q z)
    openPathCoeff (AF z) (B z) (AG z) (H z) R.toRows₁ R.toRows₂
      (actualCreation Pplus Jspin (P1 z)) (actualRemoval Pminus (P1 z)) (slots i) p
  pairCoeff z i j p :=
    let R := compressedRows (AF z) (B z) (AG z) (P0 z) (H z) (Q z)
    nativeThreeListPathCoeff slots Pplus Pminus Jspin (P1 z)
      (internal (AF z) (B z) R.toRows₁) h i j p
  target _ p := openTarget p
  out := out
  h := h
  scalar := scalar

end Step17Source.Occupied.Marked
