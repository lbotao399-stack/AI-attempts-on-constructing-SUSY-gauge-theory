import ActualOldPhysicalExteriorCoefficientConjugation432
import OriginalActualThreeListArgumentMatrices948
import ActualOldWholeTensorWickPatternCovariance432

/-! Literal original signed creator/removal slots and
physical Fock lift. Exterior coefficient space is NOT the
operator CAR algebra: this map is the covariant signed
open-word action, while contraction scalars transform
by their own true physical pair kernel. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualWickOrderedRecords851
open scoped BigOperators Matrix
noncomputable section
variable {M:ℕ+}
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "f"=>Slot M.val
local notation "O"=>SignedSlot f
local notation "V"=>O→₀ℂ
local notation "Ext"=>ExteriorAlgebra ℂ V
local notation "ι"=>ExteriorAlgebra.ι ℂ

def actualOldFockCreatorVector432(v:f→ℂ):V:=
  ∑j:f,v j • signedBasis O (.inl j)
def actualOldFockRemovalVector432(v:f→ℂ):V:=
  ∑j:f,v j • signedBasis O (.inr j)

/-- R is the actual original one-particle lift in the native
site-spin-color coordinates, not a permutation of spin labels. -/
def actualOldPhysicalProperFockLetter432(R:Matrix f f ℂ):O→V
  | .inl i=>actualOldFockCreatorVector432 (fun j=>R j i)
  | .inr i=>actualOldFockRemovalVector432 (fun j=>star (R j i))

/-- Literal Rotation(1) improper Fock convention:
a†(u)↦−i a(Ru), a(u)↦i a†(Ru), anti-linear overall.
Annihilation coordinates are conjugate-linear in u.
R is the genuine charge-preserving physical Fock lift
(not the physical λ lift with its different phase). -/
def actualOldPhysicalImproperFockLetter432(R:Matrix f f ℂ):O→V
  | .inl i=> (-Complex.I) • actualOldFockRemovalVector432 (fun j=>star (R j i))
  | .inr i=> Complex.I • actualOldFockCreatorVector432 (fun j=>R j i)

/-- Original independent charge antiunitary u↦J bar u:
preserves the signed creator and removal species. -/
def actualOldPhysicalChargeFockLetter432(J:Matrix f f ℂ):O→V:=
  actualOldPhysicalProperFockLetter432 J

def actualOldPhysicalProperFockExterior432(R:Matrix f f ℂ):Ext→+*Ext:=
  (actualOpenTransfer (actualOldPhysicalProperFockLetter432 R)).toRingHom

def actualOldPhysicalImproperFockExterior432(R:Matrix f f ℂ):Ext→+*Ext:=
  (actualOpenTransfer (actualOldPhysicalImproperFockLetter432 R)).toRingHom.comp
    actualOldPhysicalExteriorConjugateRing432

def actualOldPhysicalChargeFockExterior432(J:Matrix f f ℂ):Ext→+*Ext:=
  (actualOpenTransfer (actualOldPhysicalChargeFockLetter432 J)).toRingHom.comp
    actualOldPhysicalExteriorConjugateRing432

theorem actualOldPhysicalFockConjugateBasis432(i:O):
    actualOldPhysicalExteriorConjugateRing432 (ι (signedBasis O i))=
      ι (signedBasis O i):=by
  have he:actualOutputBasis (O:=O) {i}=ι (signedBasis O i):=by
    simpa [openProduct] using actualSortedOpenBasis (O:=O) [i] (by simp)
  rw [←he]
  apply (actualOutputBasis (O:=O)).repr.injective
  ext A
  change actualOutputCoefficient A (actualOldPhysicalExteriorConjugate432 _)=
    actualOutputCoefficient A _
  rw [actualOldPhysicalExteriorConjugateCoeff432]
  by_cases h:A={i} <;> simp [actualOutputCoefficient,Module.Basis.coord_apply,h]

theorem actualOldPhysicalProperFockGenerator432(R:Matrix f f ℂ)(i:O):
    actualOldPhysicalProperFockExterior432 R (ι (signedBasis O i))=
      ι (actualOldPhysicalProperFockLetter432 R i):=
  actualOpenTransferBasis _ i

theorem actualOldPhysicalImproperFockGenerator432(R:Matrix f f ℂ)(i:O):
    actualOldPhysicalImproperFockExterior432 R (ι (signedBasis O i))=
      ι (actualOldPhysicalImproperFockLetter432 R i):=by
  unfold actualOldPhysicalImproperFockExterior432
  rw [RingHom.comp_apply,actualOldPhysicalFockConjugateBasis432]
  exact actualOpenTransferBasis _ i

theorem actualOldPhysicalChargeFockGenerator432(J:Matrix f f ℂ)(i:O):
    actualOldPhysicalChargeFockExterior432 J (ι (signedBasis O i))=
      ι (actualOldPhysicalChargeFockLetter432 J i):=by
  unfold actualOldPhysicalChargeFockExterior432
  rw [RingHom.comp_apply,actualOldPhysicalFockConjugateBasis432]
  exact actualOpenTransferBasis _ i

theorem actualOldPhysicalProperFockSmul432(R:Matrix f f ℂ)(c:ℂ)(F:Ext):
    actualOldPhysicalProperFockExterior432 R (c•F)=
      c•actualOldPhysicalProperFockExterior432 R F:=
  map_smul _ _ _

theorem actualOldPhysicalImproperFockSmul432(R:Matrix f f ℂ)(c:ℂ)(F:Ext):
    actualOldPhysicalImproperFockExterior432 R (c•F)=
      star c•actualOldPhysicalImproperFockExterior432 R F:=by
  unfold actualOldPhysicalImproperFockExterior432
  simp only [RingHom.comp_apply,actualOldPhysicalExteriorConjugateSmul432]
  exact map_smul _ _ _

theorem actualOldPhysicalChargeFockSmul432(J:Matrix f f ℂ)(c:ℂ)(F:Ext):
    actualOldPhysicalChargeFockExterior432 J (c•F)=
      star c•actualOldPhysicalChargeFockExterior432 J F:=by
  unfold actualOldPhysicalChargeFockExterior432
  simp only [RingHom.comp_apply,actualOldPhysicalExteriorConjugateSmul432]
  exact map_smul _ _ _

theorem actualOldPhysicalImproperFockWord432(R:Matrix f f ℂ)(w:List O):
    actualOldPhysicalImproperFockExterior432 R (openProduct (signedBasis O) w)=
      openProduct (actualOldPhysicalImproperFockLetter432 R) w:=by
  induction w with
  | nil=>simp [openProduct]
  | cons i w ih=>simp [openProduct,map_mul,actualOldPhysicalImproperFockGenerator432,ih]

theorem actualOldPhysicalChargeFockWord432(J:Matrix f f ℂ)(w:List O):
    actualOldPhysicalChargeFockExterior432 J (openProduct (signedBasis O) w)=
      openProduct (actualOldPhysicalChargeFockLetter432 J) w:=by
  induction w with
  | nil=>simp [openProduct]
  | cons i w ih=>simp [openProduct,map_mul,actualOldPhysicalChargeFockGenerator432,ih]

end
end Step17Source.Occupied.Marked
