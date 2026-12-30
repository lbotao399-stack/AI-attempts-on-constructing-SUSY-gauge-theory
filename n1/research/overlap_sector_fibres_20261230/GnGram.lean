import GnClaim
import DmForm

/-!
# Hermitian forms from arbitrary polynomial states
-/

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff SchwartzMap
open GoT GoT.Theory
open SpacetimeMixing LocalCommutant MixedVacuum VacuumCorner InvariantClosure
open SectorSpectrum DominatedState
namespace SectorGNS
variable {T : Theory}

variable {φ : localPoly T →ₗ[ℂ] ℂ}

theorem reverse_product (s : Seed T) (A B : localPoly T) :
    Adj T (times (rev s A) B) (times (rev s B) A) :=
  (rev_adj s A).symm.mul (rev_adj s B)

def gram (s : Seed T) (h : State T φ) : PreInnerProductSpace.Core ℂ (localPoly T) where
  inner := ker s φ
  conj_inner_symm A B := (h.2.1 _ _ (reverse_product s B A)).symm
  re_inner_nonneg A := (h.2.2 A (rev s A) (times (rev s A) A) (rev_adj s A) rfl).2
  add_left := add_l s φ
  smul_left A B r := smul_l s φ r A B

theorem left_identity (s : Seed T) {A D : localPoly T} (a : Adj T A D)
    (B C : localPoly T) : ker s φ C (times A B) = ker s φ (times D C) B := by
  have i : IsAdj A.val D.val := a
  have b : (rev s (times D C)).val = (rev s C).val * A.val :=
    (rev_adj s (times D C)).unique (i.symm.mul (rev_adj s C))
  unfold DominatedState.ker
  apply congrArg φ
  apply Subtype.ext
  change (rev s C).val * (A.val * B.val) = (rev s (times D C)).val * B.val
  rw [b,mul_assoc]

#print axioms SectorGNS.reverse_product
#print axioms SectorGNS.gram
#print axioms SectorGNS.left_identity
end SectorGNS
