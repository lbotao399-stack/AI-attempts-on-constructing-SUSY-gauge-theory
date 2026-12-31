import OriginalActualRepairGeneratedRecord851

/-! Original finite signed record distinction with the tag inverse
needed when signedAxis is the pullback of axisPerm's forward action.
The old distinct theorem remains correct for its displayed tag;
this corollary uses the actual underlying identity premise. -/
namespace XuGap.ActualRepairInstructionOrbit851
open ActualNativeFaceSelectorBall851
noncomputable section
variable {n:ℕ}[NeZero n]
local instance : Fintype PhysicalSignedTagGroup:=Fintype.ofFinite _
local instance (R:ℕ):DecidableEq (RecordDisplacement R):=Classical.decEq _
local instance : NeZero (384*n):=⟨by have hn:=NeZero.ne n;omega⟩

theorem actualGeneratedNearbyRecordDistinctInverseTag432 (r:ℕ)
    (a:DisplacementFields (n:=n) (384*r)×ScaledMarks n PhysicalSignedTagGroup)
    (ha:0<instructionLaw (384*r) a)
    (p:Equiv.Perm (Fin 4))(e:Fin 4→Bool)(c:Multiplicative (ZMod 2))(t x:Index)
    (hnear:∀j,|(signedAxis p e x+t-x) j|≤(r:ℤ))
    (hne:signedAxis p e x+t≠x):
    ¬(physicalColorRecordsAgree p e r (actualColorLift (384*r) a.1) x (signedAxis p e x+t) ∧
      physicalAuxRecordsAgree p e (actualSignedTag p e c)⁻¹ r
        (actualAuxLift a.2) x (signedAxis p e x+t)):=by
  apply actualFiniteRecordDistinct p e (actualSignedTag p e c)⁻¹ t x r hnear hne
  · intro h
    exact actualSignedTagIdentity p e c (inv_eq_one.mp h)
  · intro v z hv hb
    exact positiveInstructionProper (384*r) a ha v z (by intro j;exact_mod_cast hb j) hv

#print axioms actualGeneratedNearbyRecordDistinctInverseTag432
end
end XuGap.ActualRepairInstructionOrbit851
