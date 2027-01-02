import ActualFirstSignedPhysicalStoredRead432
import ActualNativeFieldPaperReindex432
import Paper.Step02

/-! Exact extracted current ordinary signed physical site/edge
reindex and same original field pull. Independent of old copied
affine rows or one-step DQ fit. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01
open scoped BigOperators Matrix
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local notation "H"=>ActualFirstSignedChannel432

def actualOldOrdinarySignedStoredInv432 (h:H)(center:Paper.Lattice N)
    (e:(Paper.Lattice N×Fin 4)):(Paper.Lattice N×Fin 4):=
  let i:=h.1.symm e.2
  let y:=if h.2 i then e.1 else e.1+Paper.unitStep e.2
  (center+actualFirstSignedSiteInv432 h (y-center),i)

theorem actualOldOrdinarySignedStoredInv_left432 (h:H)(center:Paper.Lattice N)
    (e:(Paper.Lattice N×Fin 4)):
    actualOldOrdinarySignedStoredInv432 h center
      (actualFirstSignedMidStoredAt432 N h center e)=e:=by
  rcases e with ⟨x,i⟩
  cases hs:h.2 i <;> simp [actualOldOrdinarySignedStoredInv432,
    actualFirstSignedMidStoredAt432,actualFirstSignedMidSiteAt432,hs,
    actualFirstSignedSiteInv_left432]

theorem actualOldOrdinarySignedStoredInv_right432 (h:H)(center:Paper.Lattice N)
    (e:(Paper.Lattice N×Fin 4)):
    actualFirstSignedMidStoredAt432 N h center
      (actualOldOrdinarySignedStoredInv432 h center e)=e:=by
  rcases e with ⟨x,j⟩
  cases hs:h.2 (h.1.symm j) <;> simp [actualOldOrdinarySignedStoredInv432,
    actualFirstSignedMidStoredAt432,actualFirstSignedMidSiteAt432,hs,
    actualFirstSignedSiteInv_right432]

/-- Exact native/paper stored-link permutation with actual cut
and actual H channel. It is not a fresh choice of parent cell. -/
def actualOldOrdinarySignedNativeStored432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):Link N.val:=
  let p:=actualFirstSignedMidStoredAt432 N h (cutF+1) (siteEquiv N cutF e.1,e.2)
  ((siteEquiv N cutF).symm p.1,p.2)

def actualOldOrdinarySignedNativeStoredInv432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):Link N.val:=
  let p:=actualOldOrdinarySignedStoredInv432 h (cutF+1) (siteEquiv N cutF e.1,e.2)
  ((siteEquiv N cutF).symm p.1,p.2)

theorem actualOldOrdinarySignedNativeStoredInv_left432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):
    actualOldOrdinarySignedNativeStoredInv432 cutF h
      (actualOldOrdinarySignedNativeStored432 cutF h e)=e:=by
  simp [actualOldOrdinarySignedNativeStoredInv432,actualOldOrdinarySignedNativeStored432,
    actualOldOrdinarySignedStoredInv_left432]

theorem actualOldOrdinarySignedNativeStoredInv_right432
    (cutF:Paper.Lattice N)(h:H)(e:Link N.val):
    actualOldOrdinarySignedNativeStored432 cutF h
      (actualOldOrdinarySignedNativeStoredInv432 cutF h e)=e:=by
  simp [actualOldOrdinarySignedNativeStoredInv432,actualOldOrdinarySignedNativeStored432,
    actualOldOrdinarySignedStoredInv_right432]

def actualOldOrdinarySignedInputColor432
    (Ubar:Config N.val)(cutF:Paper.Lattice N)(h:H)(e:Link N.val)(c d:Fin 3):ℝ:=
  let old:=actualOldOrdinarySignedNativeStoredInv432 cutF h e
  if h.2 old.2 then if d=c then 1 else 0
  else -(Paper.adjoint ((HeldHaar.ownerLink (Ubar e))⁻¹) d c).re

/-- Physical signed left coordinate is pulled back once; on a
negative channel edge it is −Ad(Ubar_e^{-1}) of the actual
color strike. This is the reference row derivative reentry, not
a multiplication by the physical outer noise mismatch. -/
def actualOldOrdinaryPhysicalColumn432
    (Ubar:Config N.val)(cutF:Paper.Lattice N)(h:H)
    (D:(Link N.val×Fin 3)→ℝ)(q:Link N.val×Fin 3):ℝ:=
  ∑ d:Fin 3,actualOldOrdinarySignedInputColor432 Ubar cutF h q.1 q.2 d*
    D (actualOldOrdinarySignedNativeStoredInv432 cutF h q.1,d)

theorem actualOldOrdinaryPhysicalColumnOutside432
    (Ubar:Config N.val)(cutF:Paper.Lattice N)(h:H)
    (P:Finset (Link N.val))(D:(Link N.val×Fin 3)→ℝ)
    (hD:∀e d,e∉P→D (e,d)=0)(q:Link N.val×Fin 3)
    (hq:q.1∉P.image (actualOldOrdinarySignedNativeStored432 cutF h)):
    actualOldOrdinaryPhysicalColumn432 Ubar cutF h D q=0:=by
  have hn:actualOldOrdinarySignedNativeStoredInv432 cutF h q.1∉P:=fun hp=>
    hq (Finset.mem_image.mpr ⟨_,hp,actualOldOrdinarySignedNativeStoredInv_right432 cutF h q.1⟩)
  unfold actualOldOrdinaryPhysicalColumn432
  apply Finset.sum_eq_zero
  intro d _
  rw [hD _ _ hn,mul_zero]

/-- Literal physical stored signed pull, for either native grid. -/
def actualOldOrdinarySignedNativeField432 (N:ℕ+)(cut:Paper.Lattice N)
    (U:Config N.val)(h:H):Config N.val:=
  sourceConfig N cut (actualFirstSignedMidPullFieldAt432 N h (cut+1)
    (actualNativeFieldToPaper N cut U))


end Step17Source.Occupied.Marked
