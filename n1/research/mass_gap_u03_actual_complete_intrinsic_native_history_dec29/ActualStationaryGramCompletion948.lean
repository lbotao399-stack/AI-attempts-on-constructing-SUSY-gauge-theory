import Mathlib

/-! Original rectangular R:F⊕emptyG→G Gram lives on the true
target. If using a common square ambient packet, complete the
unused source with identity, NEVER invert zero padding. -/
noncomputable section
namespace XuGap.ActualStationaryGramCompletion948
open scoped Matrix
open Matrix
variable {F G:Type*} [Fintype F] [Fintype G] [DecidableEq F] [DecidableEq G]

def padRect (R:Matrix G F ℂ):Matrix (F⊕G) (F⊕G) ℂ :=
  fromBlocks 0 0 R 0

def padSource (P:Matrix F F ℂ):Matrix (F⊕G) (F⊕G) ℂ :=
  fromBlocks P 0 0 0

def completeTarget (Z:Matrix G G ℂ):Matrix (F⊕G) (F⊕G) ℂ :=
  fromBlocks (1:Matrix F F ℂ) 0 0 Z

def sourceIdentity :Matrix (F⊕G) (F⊕G) ℂ :=
  fromBlocks (1:Matrix F F ℂ) 0 0 0

omit [DecidableEq F] [DecidableEq G] in
theorem pad_gram (R:Matrix G F ℂ) (P:Matrix F F ℂ):
    (padRect R:Matrix (F⊕G) (F⊕G) ℂ)*padSource P*(padRect R)ᴴ =
    fromBlocks 0 0 0 (R*P*Rᴴ) := by
  simp [padRect,padSource,fromBlocks_conjTranspose,fromBlocks_multiply]

omit [DecidableEq G] in
theorem complete_gram (R:Matrix G F ℂ) (P:Matrix F F ℂ):
    (padRect R:Matrix (F⊕G) (F⊕G) ℂ)*padSource P*(padRect R)ᴴ+sourceIdentity =
    completeTarget (R*P*Rᴴ) := by
  rw [pad_gram]
  simp [sourceIdentity,completeTarget,fromBlocks_add]

theorem complete_inverse (Z Q:Matrix G G ℂ) (hZ:Z*Q=1) (hQ:Q*Z=1):
    (completeTarget (F:=F) Z)*(completeTarget (F:=F) Q)=1 ∧
    (completeTarget (F:=F) Q)*(completeTarget (F:=F) Z)=1 := by
  constructor <;> simp [completeTarget,fromBlocks_multiply,hZ,hQ,fromBlocks_one]

end XuGap.ActualStationaryGramCompletion948
end

#print axioms XuGap.ActualStationaryGramCompletion948.pad_gram
#print axioms XuGap.ActualStationaryGramCompletion948.complete_gram
#print axioms XuGap.ActualStationaryGramCompletion948.complete_inverse
