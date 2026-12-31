import ActualOldCompleteRawMarkCarrier432

/-! Actual finite original force mark expansion into exactly TWO
physical scalar carriers for each genuine incident positive p.
This is a genuine dependent label roster of the old field equation,
not a parameter for arbitrary force words or duplicate K marks. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open scoped BigOperators Matrix
noncomputable section
variable {n k:ℕ}[NeZero n]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))(x:Site n)

abbrev ActualOldPhysicalForwardForce432:=
  {s:OldForwardForceMark n // s.2.2.2∈actualOldPhysicalDensityHitRoster (x,s.1)}

abbrev ActualOldPhysicalBackwardForce432:=
  {s:OldBackwardForceMark n // s.2.2.2.2∈actualOldPhysicalDensityHitRoster
    (retreat x s.1,s.1)}

abbrev ActualOldPhysicalForceLabel432:=
  ActualOldPhysicalForwardForce432 x⊕ActualOldPhysicalBackwardForce432 x

/-- The source's original one finite force index, including
one actual p, without invented off-incidence labels. -/
def actualOldPhysicalForceNativeIndex432:
    ActualOldPhysicalForceLabel432 x→OldE2RawMark n
  | .inl f=>.inr (.inr (.inl f.val))
  | .inr b=>.inr (.inr (.inr b.val))

/-- false = ordinary Wilson force on unchanged scalar;
true = the UNIQUE actual good or existing K collar branch.
No third term or arbitrary source carrier. -/
def actualOldPhysicalForceCarrier432(p:OldPlaquetteIndex n)(collar:Bool):
    ActualOldForceCarrier432 D p:=
  if collar then actualOldSelectedCollarCarrier432 p else .wilson

def actualOldPhysicalForceMark432
    (i:ActualOldPhysicalForceLabel432 x)(collar:Bool):ActualOldCompleteRawMark432 D x k:=
  match i with
  | .inl ⟨(ν,a,b,p),hp⟩=>.forceForward ν a b p hp
      (actualOldPhysicalForceCarrier432 D p collar)
  | .inr ⟨(ν,a,b,c,p),hp⟩=>.forceBackward ν a b c p hp
      (actualOldPhysicalForceCarrier432 D p collar)

/-- Whole bare density check only; ordinary selected chronology
uses the actual numbered E/K list and its one modified local
factor instead of this entire product. -/
def actualOldPhysicalForceCheck432(β:ℝ)(U:Config n)
    (i:ActualOldPhysicalForceLabel432 x)(collar:Bool):ℂ:=
  match i with
  | .inl ⟨(ν,a,b,p),hp⟩=>
    actualOldForceCarrierBareCheck432 (colorRotation (x,ν) a) β p U
      (actualOldPhysicalForceCarrier432 D p collar)
  | .inr ⟨(ν,a,b,c,p),hp⟩=>
    actualOldForceCarrierBareCheck432 (colorRotation (retreat x ν,ν) c) β p U
      (actualOldPhysicalForceCarrier432 D p collar)

theorem actualOldPhysicalForceWord432
    (i:ActualOldPhysicalForceLabel432 x)(collar:Bool):
    actualOldCompleteRawMarkWord432 (actualOldPhysicalForceMark432 (k:=k) D x i collar)=
      actualOldE2MarkWord x (actualOldPhysicalForceNativeIndex432 x i):=by
  rcases i with ⟨⟨ν,a,b,p⟩,hp⟩|⟨⟨ν,a,b,c,p⟩,hp⟩ <;> rfl

/-- Exact selected raw density-force term: the old literal finite
term equals the two actual carrier alternatives (same raw word).
Each carrier keeps the same physical force generator, and
backward Ad reads are not differentiated or resampled. -/
theorem actualOldPhysicalForceTwoCarrierExact432
    (β h t:ℝ)(U:Config n)(α:Fin 2)(i:ActualOldPhysicalForceLabel432 x)
    (hw:∀R:LinkRotation n,∀p:OldPlaquetteIndex n,
      Along R.flow (actualOldWilsonFactor432 β p) U)
    (hk:∀R:LinkRotation n,∀p:OldPlaquetteIndex n,
      Along R.flow (actualOldCollarFactor432 p) U)
    (hgood:∀p:OldPlaquetteIndex n,¬actualOldStartupTouched432 D.flags p→
      actualOldCollarFactor432 p U≠0):
    (∑c:Bool,(actualOldCompleteRawMarkLocal432 β h t U α
        (actualOldPhysicalForceMark432 (k:=k) D x i c)*
      actualOldPhysicalForceCheck432 D x β U i c) •
        letters ((actualOldCompleteRawMarkWord432
          (actualOldPhysicalForceMark432 (k:=k) D x i c)).map axis))=
      actualOldE2RawMarkTerm β h t U x α (actualOldPhysicalForceNativeIndex432 x i):=by
  simp_rw [actualOldPhysicalForceWord432,←Finset.sum_smul]
  unfold actualOldE2RawMarkTerm
  congr 1
  rcases i with ⟨⟨ν,a,b,p⟩,hp⟩|⟨⟨ν,a,b,c,p⟩,hp⟩
  · simp [actualOldPhysicalForceMark432,actualOldPhysicalForceCheck432,
      actualOldPhysicalForceCarrier432,actualOldPhysicalForceNativeIndex432,
      actualOldCompleteRawMarkLocal432,actualOldE2MarkDensityRole,actualOldE2MarkCoefficient,
      hp,Fintype.sum_bool]
    rw [←actualOldSelectedCarrierExact432 (D:=D) (colorRotation (x,ν) a) β p U
      (hw _ _) (hk _ _) (hgood p)]
    ring
  · simp [actualOldPhysicalForceMark432,actualOldPhysicalForceCheck432,
      actualOldPhysicalForceCarrier432,actualOldPhysicalForceNativeIndex432,
      actualOldCompleteRawMarkLocal432,actualOldE2MarkDensityRole,actualOldE2MarkCoefficient,
      hp,Fintype.sum_bool]
    rw [←actualOldSelectedCarrierExact432 (D:=D) (colorRotation (retreat x ν,ν) c) β p U
      (hw _ _) (hk _ _) (hgood p)]
    ring

end
end XuGap.ActualMicroscopicRowsU01
