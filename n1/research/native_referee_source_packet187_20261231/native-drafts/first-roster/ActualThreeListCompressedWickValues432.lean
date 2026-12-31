import ActualThreeListContinuedPairPath432
import OriginalActualGeneratedComponentIntegrated851
import XuGap.ActualStationaryRectangularEnds948

/-! Direct W computation from the SAME actual compressed K,T rows.
Each open occurrence is an ordered product of actual rectangular
matrix factors with the literal intermediate labels. The output
bank distinguishes formal particle and hole generators even when
their evaluated projected physical vectors are linearly dependent.
No singular fine physical inverse. -/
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
abbrev EndLabel (G : Type*) := Sum G G
abbrev OpenPath (F G J : Type*) :=
  Sum (G×J×F) (G×F×F×J×G)

/-- Open end target includes particle/hole sector. -/
def openTarget (p : OpenPath F G J) : EndLabel G :=
  match p with
  | .inl (g,_,_)=>.inl g
  | .inr (g,_,_,_,_)=>.inr g

def openPathCoeff (AF : Matrix J F ℂ) (B : Matrix F F ℂ)
    (AG : Matrix J G ℂ) (H : Matrix G G ℂ)
    (K : Matrix F J ℂ) (T : Matrix G J ℂ)
    (X : Matrix F (ActualSlots F) ℂ) (Y : Matrix (ActualSlots F) F ℂ)
    (i : ActualSlots F) (p : OpenPath F G J) : ℂ :=
  match p with
  | .inl (g,j,f) => T g j * AF j f * X f i
  | .inr (g,f,f',j,g') => Y i f * B f f' * K f' j * AG j g' * H g' g

/-- True input/output open end matrices use the SAME K,T as M. -/
theorem openParticlePath_sum
    (AF : Matrix J F ℂ) (B : Matrix F F ℂ) (AG : Matrix J G ℂ)
    (H : Matrix G G ℂ) (K : Matrix F J ℂ) (T : Matrix G J ℂ)
    (X : Matrix F (ActualSlots F) ℂ) (Y : Matrix (ActualSlots F) F ℂ)
    (i : ActualSlots F) (g : G) :
    ∑ p : J×F,openPathCoeff AF B AG H K T X Y i (.inl (g,p.1,p.2)) =
      (particleEnd T AF * X) g i := by
  simp [openPathCoeff,particleEnd,Fintype.sum_prod_type,Matrix.mul_apply,
    Finset.sum_mul,Finset.sum_comm,mul_assoc]

theorem openHolePath_sum
    (AF : Matrix J F ℂ) (B : Matrix F F ℂ) (AG : Matrix J G ℂ)
    (H : Matrix G G ℂ) (K : Matrix F J ℂ) (T : Matrix G J ℂ)
    (X : Matrix F (ActualSlots F) ℂ) (Y : Matrix (ActualSlots F) F ℂ)
    (i : ActualSlots F) (g : G) :
    ∑ p : F×F×J×G,openPathCoeff AF B AG H K T X Y i
      (.inr (g,p.1,p.2.1,p.2.2.1,p.2.2.2)) =
      (Y*holeEnd B K AG H) i g := by
  simp [openPathCoeff,holeEnd,Fintype.sum_prod_type,Matrix.mul_apply,
    Finset.sum_mul,Finset.mul_sum,Finset.sum_comm,mul_assoc]

/-- All three lists on ONE selected history. The supplied chart matrices
are literal occupied source matrices; Q is the same compressed inverse
used by native actual_KT_identities. scalar is the actual complete
branch coefficient and common scalar price, not an extra vacuum. -/
def actualCompressedWickValues {n : ℕ} [LinearOrder (EndLabel G)]
    (slots : Fin n → ActualSlots F)
    (AF : Z→Matrix J F ℂ) (B : Z→Matrix F F ℂ)
    (AG : Z→Matrix J G ℂ) (P : Z→Matrix F F ℂ)
    (H : Z→Matrix G G ℂ) (Q : Z→Matrix J J ℂ)
    (Pplus Pminus Jspin : Matrix F F ℂ)
    (h : ℝ) (out : Finset (EndLabel G)) (scalar : Z→ℂ) :
    ActualWickValues (Z:=Z) (Out:=EndLabel G)
      (O:=fun _ : Fin n=>OpenPath F G J)
      (PT:=fun _ _ : Fin n=>PairPath F) (SK:=Fin n) where
  key := Function.Embedding.refl _
  openCoeff z i p :=
    let R := compressedRows (AF z) (B z) (AG z) (P z) (H z) (Q z)
    openPathCoeff (AF z) (B z) (AG z) (H z) R.toRows₁ R.toRows₂
      (actualCreation Pplus Jspin (P z)) (actualRemoval Pminus (P z)) (slots i) p
  pairCoeff z i j p :=
    let R := compressedRows (AF z) (B z) (AG z) (P z) (H z) (Q z)
    nativeThreeListPathCoeff slots Pplus Pminus Jspin (P z)
      (internal (AF z) (B z) R.toRows₁) h i j p
  target _ p := openTarget p
  out := out
  h := h
  scalar := scalar

#print axioms openParticlePath_sum
#print axioms openHolePath_sum
end Step17Source.Occupied.Marked
