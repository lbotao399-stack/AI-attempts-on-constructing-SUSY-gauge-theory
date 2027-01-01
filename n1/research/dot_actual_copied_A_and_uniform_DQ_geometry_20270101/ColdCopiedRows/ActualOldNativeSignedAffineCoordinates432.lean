import OriginalActualReplicaPlaquetteRebound851
import XuGap.ActualU1AdjointAlgebraU01
import Mathlib.Data.Fintype.Perm

/-! Literal native signed-coordinate formula of the original copied-field
affine row. Source correspondence: B7ActualOldOrdinarySharedReferenceTable432,
ActualOldNativeSignedCoordRead432, ActualOldSignedNativePositiveStored432,
ActualOldNativeSignedStoredValue432. The old Paper-to-native source seam is
not asserted as a theorem here; native identity reentry is exact. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix
noncomputable section

abbrev ActualOldNativeAffineChannel432 := Equiv.Perm (Fin 4) × (Fin 4→Bool)
def actualOldNativeAffineIdentityChannel432:ActualOldNativeAffineChannel432:=(Equiv.refl _,fun _=>true)

variable {n:ℕ}[NeZero n]
/-- Same actual centered signed coordinates, with positive stored read on
the predecessor in the negative direction. -/
def actualOldNativeAffineSignedSite432(h:ActualOldNativeAffineChannel432)(x:Site n):Site n:=
  fromNativeSite (fun j=>if h.2 (h.1.symm j) then toNativeSite x (h.1.symm j)
    else -toNativeSite x (h.1.symm j))

def actualOldNativeAffineSignedSiteInv432(h:ActualOldNativeAffineChannel432)(x:Site n):Site n:=
  fromNativeSite (fun i=>if h.2 i then toNativeSite x (h.1 i) else -toNativeSite x (h.1 i))

def actualOldNativeAffineSignedStored432(h:ActualOldNativeAffineChannel432)(e:Link n):Link n:=
  let x:=actualOldNativeAffineSignedSite432 h e.1
  let j:=h.1 e.2
  (if h.2 e.2 then x else retreat x j,j)

def actualOldNativeAffineSignedStoredInv432(h:ActualOldNativeAffineChannel432)(e:Link n):Link n:=
  let i:=h.1.symm e.2
  (actualOldNativeAffineSignedSiteInv432 h (if h.2 i then e.1 else advance e.1 e.2),i)

def actualOldNativeAffineSignedField432(U:Config n)(h:ActualOldNativeAffineChannel432):Config n:=
  fun e=>if h.2 e.2 then U (actualOldNativeAffineSignedStored432 h e)
    else (U (actualOldNativeAffineSignedStored432 h e))⁻¹

def actualOldNativeAffinePhysicalColumn432(U:Config n)(h:ActualOldNativeAffineChannel432)
    (D:(Link n×Fin 3)→ℝ)(q:Link n×Fin 3):ℝ:=
  let old:=actualOldNativeAffineSignedStoredInv432 h q.1
  ∑d:Fin 3,(if h.2 old.2 then (if d=q.2 then (1:ℝ) else 0)
    else -adjColor ((U q.1)⁻¹) d q.2)*D (old,d)

theorem actualOldNativeAffineSiteIdentity432(x:Site n):
    actualOldNativeAffineSignedSite432 actualOldNativeAffineIdentityChannel432 x=x:=by
  apply siteCoordInjective
  intro j
  unfold actualOldNativeAffineSignedSite432
  rw [fromNativeSiteCoord]
  simp [actualOldNativeAffineIdentityChannel432,toNativeSite]

theorem actualOldNativeAffineStoredInvIdentity432(e:Link n):
    actualOldNativeAffineSignedStoredInv432 actualOldNativeAffineIdentityChannel432 e=e:=by
  rcases e with ⟨x,i⟩
  unfold actualOldNativeAffineSignedStoredInv432 actualOldNativeAffineSignedSiteInv432
  simp only [actualOldNativeAffineIdentityChannel432,Equiv.refl_symm,Equiv.refl_apply,if_true]
  congr 1
  apply siteCoordInjective
  intro j
  rw [fromNativeSiteCoord]
  simp [toNativeSite]

theorem actualOldNativeAffineSignedFieldIdentity432(U:Config n):
    actualOldNativeAffineSignedField432 U actualOldNativeAffineIdentityChannel432=U:=by
  funext e
  change U (actualOldNativeAffineSignedSite432 actualOldNativeAffineIdentityChannel432 e.1,e.2)=U e
  rw [actualOldNativeAffineSiteIdentity432]

theorem actualOldNativeAffinePhysicalColumnIdentity432(U:Config n)
    (D:(Link n×Fin 3)→ℝ)(q:Link n×Fin 3):
    actualOldNativeAffinePhysicalColumn432 U actualOldNativeAffineIdentityChannel432 D q=D q:=by
  unfold actualOldNativeAffinePhysicalColumn432
  dsimp only
  rw [actualOldNativeAffineStoredInvIdentity432]
  simp only [actualOldNativeAffineIdentityChannel432,if_true,ite_mul,one_mul,zero_mul]
  classical
  rw [Finset.sum_eq_single q.2]
  · simp
  · intro d _ hd
    simp [hd]
  · simp
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffineSignedFieldIdentity432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAffinePhysicalColumnIdentity432
