import OriginalActualRepairInstructionLaw851
import OriginalActualRepairSignedTagGroup851
import Mathlib.Tactic

/-! Bind generated complete physical auxiliary law to the actual
nearby-distinct instruction record theorem. The proper-displacement
premise now comes from the literal normalized positive-support
cycle product; the group identity premise from actual signed tag.
No arbitrary proper site coloring or supplied geometric uniqueness. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem generatedInstructionExists (r:ℕ)(hn:2*(384*r)<n):
    ∃a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup,
      0 < instructionLaw (384*r) a:=by
  classical
  by_contra! h
  have hsum:=instructionMass (n:=n) (384*r) hn (G:=PhysicalSignedTagGroup)
  have hs:∑ a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup,
      instructionLaw (384*r) a≤0:=Finset.sum_nonpos (fun a _=>h a)
  rw [hsum] at hs
  norm_num at hs

theorem actualGeneratedNearbyRecordDistinct (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha : 0 < instructionLaw (384*r) a)
    (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(c:Multiplicative (ZMod 2))(t x:Index)
    (hnear:∀j,|(signedAxis p e x+t-x) j|≤(r:ℤ))
    (hne:signedAxis p e x+t≠x):
    ¬(physicalColorRecordsAgree p e r (actualColorLift (384*r) a.1) x (signedAxis p e x+t) ∧
      physicalAuxRecordsAgree p e (actualSignedTag p e c) r (actualAuxLift a.2) x (signedAxis p e x+t)):=by
  apply actualFiniteRecordDistinct p e (actualSignedTag p e c) t x r hnear hne
  · exact actualSignedTagIdentity p e c
  · intro v z hv hb
    exact positiveInstructionProper (384*r) a ha v z (by intro j;exact_mod_cast hb j) hv

end
end XuGap.ActualRepairInstructionOrbit851
#print axioms XuGap.ActualRepairInstructionOrbit851.generatedInstructionExists
#print axioms XuGap.ActualRepairInstructionOrbit851.actualGeneratedNearbyRecordDistinct
