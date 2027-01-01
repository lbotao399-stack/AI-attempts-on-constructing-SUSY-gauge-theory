import ActualOldStartupMarkedEKOwner432
import ActualOldEquationRawPathTerms
import ActualOldRawCanonicalChronology432

/-! The literal dependent original full marked raw label roster.
Force uses one true incident positive plaquette and exact
carrier (Wilson/local good collar/whole K owner). Ordinary
E1/E2 path terms keep the raw overlap grouped path. No extra
vacuum weight is included in a local chronological scalar. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open OriginalActualThreeListArgumentMatrices948
open scoped BigOperators Matrix
noncomputable section
variable {n k:ℕ}[NeZero n]

inductive ActualOldForceCarrier432
    (D:ActualOldStartupFlagGeometry432 (n:=n))(p:OldPlaquetteIndex n)
  | wilson
  | goodCollar (h:¬actualOldStartupTouched432 D.flags p)
  | exceptionalCollar (h:actualOldStartupTouched432 D.flags p)

def actualOldForceCarrierOwner432
    (D:ActualOldStartupFlagGeometry432 (n:=n))(p:OldPlaquetteIndex n):
    ActualOldForceCarrier432 D p→Option D.Owner432
  | .wilson=>none
  | .goodCollar _=>none
  | .exceptionalCollar h=>some (D.owner432 p h)

/-- Actual raw mark contains a TRUE positive physical strike
and selected positive plaquette; no arbitrary zero incidence
candidate is promoted into a marked component. -/
inductive ActualOldCompleteRawMark432
    (D:ActualOldStartupFlagGeometry432 (n:=n))(x:Site n)(k:ℕ)
  | equation (q:ActualOldEquationRawPath n k)
  | forceForward (ν:Fin 4)(a:Fin 3)(b:Fin 2)(p:OldPlaquetteIndex n)
      (hp:p∈actualOldPhysicalDensityHitRoster (x,ν))
      (carrier:ActualOldForceCarrier432 D p)
  | forceBackward (ν:Fin 4)(a:Fin 3)(b:Fin 2)(c:Fin 3)(p:OldPlaquetteIndex n)
      (hp:p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν))
      (carrier:ActualOldForceCarrier432 D p)

variable {D:ActualOldStartupFlagGeometry432 (n:=n)}{x:Site n}

def actualOldCompleteRawMarkWord432:
    ActualOldCompleteRawMark432 D x k→List (Slot n)
  | .equation q=>actualOldEquationPathWord x q
  | .forceForward _ a b _ _ _=>[actualOldLocalMinusSlot x a b]
  | .forceBackward _ a b _ _ _ _=>[actualOldLocalMinusSlot x a b]

def actualOldCompleteRawMarkReads432:
    ActualOldCompleteRawMark432 D x k→Finset (Link n)
  | .equation q=>actualOldEquationPathReads x q
  | .forceForward _ _ _ p _ _=>actualOldPlaquetteRead p
  | .forceBackward ν _ _ _ p _ _=>insert (retreat x ν,ν) (actualOldPlaquetteRead p)

/-- Actual local field coefficient from the true carrier. The
exceptional branch returns ONE: its k' is attached to the
existing physical K scalar of that owner instead. -/
def actualOldForceCarrierLocal432 (R:LinkRotation n)(β:ℝ)(p:OldPlaquetteIndex n)(U:Config n):
    ActualOldForceCarrier432 D p→ℂ
  | .wilson=>velocity R.flow (actualOldWilsonFactor432 β p) U/actualOldWilsonFactor432 β p U
  | .goodCollar _=>velocity R.flow (actualOldCollarFactor432 p) U/actualOldCollarFactor432 p U
  | .exceptionalCollar _=>1

/-- Exact modified owned scalar argument. Other original K
factors and Wilson residual stay untouched. This is a field
replacement on the existing positive physical p, not a new
factor in the exponential or a ratio by k_p. -/
def actualOldForceCarrierReplacement432 (R:LinkRotation n)(p:OldPlaquetteIndex n)(U:Config n):
    ActualOldForceCarrier432 D p→Option (D.Owner432×OldPlaquetteIndex n×ℂ)
  | .wilson=>none
  | .goodCollar _=>none
  | .exceptionalCollar hp=>some (D.owner432 p hp,p,velocity R.flow (actualOldCollarFactor432 p) U)

def actualOldCompleteRawMarkLocal432(β h t:ℝ)(U:Config n)(α:Fin 2):
    ActualOldCompleteRawMark432 D x k→ℂ
  | .equation q=>actualOldEquationPathCoeff β h t U x α q
  | .forceForward ν a b p _ C=>
      (1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
        (2/(β:ℂ))*(-1/2:ℂ)*
        actualOldForceCarrierLocal432 (colorRotation (x,ν) a) β p U C
  | .forceBackward ν a b c p _ C=>
      (1/((h*t:ℝ):ℂ))*gammaSpin ν (originalPlusIndex α) (originalMinusIndex b)*
        (2/(β:ℂ))*(adjColor (U (retreat x ν,ν))⁻¹ a c:ℂ)*(-1/2:ℂ)*
        actualOldForceCarrierLocal432 (colorRotation (retreat x ν,ν) c) β p U C

def actualOldCompleteRawMarkReplacement432(U:Config n):
    ActualOldCompleteRawMark432 D x k→Option (D.Owner432×OldPlaquetteIndex n×ℂ)
  | .equation _=>none
  | .forceForward ν a _ p _ C=>actualOldForceCarrierReplacement432 (colorRotation (x,ν) a) p U C
  | .forceBackward ν _ _ c p _ C=>actualOldForceCarrierReplacement432 (colorRotation (retreat x ν,ν) c) p U C

/-- Whole bare normalized density check, used ONLY to verify
that the original carrier insertion is exact before chronology.
The chronological record must use the selected E/K coefficient
and not multiply by this whole product again. -/
def actualOldForceCarrierBareCheck432 (R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):ActualOldForceCarrier432 D p→ℂ
  | .wilson=>∏q:OldPlaquetteIndex n,actualOldStartupNormFactor β q U
  | .goodCollar _=>∏q:OldPlaquetteIndex n,actualOldStartupNormFactor β q U
  | .exceptionalCollar _=>
      actualOldWilsonFactor432 β p U*velocity R.flow (actualOldCollarFactor432 p) U*
        ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,actualOldStartupNormFactor β q U

theorem actualOldForceCarrierWilsonExact432(R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n):
    actualOldForceCarrierLocal432 (D:=D) R β p U .wilson*
      actualOldForceCarrierBareCheck432 (D:=D) R β p U .wilson=
      velocity R.flow (actualOldWilsonFactor432 β p) U*actualOldCollarFactor432 p U*
      ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,actualOldStartupNormFactor β q U:=by
  have hw:actualOldWilsonFactor432 β p U≠0:=by
    unfold actualOldWilsonFactor432
    split <;> simp [Real.exp_ne_zero]
  unfold actualOldForceCarrierLocal432 actualOldForceCarrierBareCheck432
  rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ p),actualOldNormFactorSplit432 β p U]
  field_simp
  ring

theorem actualOldForceCarrierCollarExact432(R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n)(C:ActualOldForceCarrier432 D p)
    (hC:C≠.wilson)
    (hgood:¬actualOldStartupTouched432 D.flags p→actualOldCollarFactor432 p U≠0):
    actualOldForceCarrierLocal432 R β p U C*
      actualOldForceCarrierBareCheck432 R β p U C=
      actualOldWilsonFactor432 β p U*velocity R.flow (actualOldCollarFactor432 p) U*
      ∏q∈(Finset.univ:Finset (OldPlaquetteIndex n)).erase p,actualOldStartupNormFactor β q U:=by
  cases C with
  | wilson=>exact False.elim (hC rfl)
  | goodCollar hp=>
    unfold actualOldForceCarrierLocal432 actualOldForceCarrierBareCheck432
    rw [←Finset.mul_prod_erase _ _ (Finset.mem_univ p),actualOldNormFactorSplit432 β p U]
    field_simp [hgood hp]
    ring
  | exceptionalCollar hp=>simp [actualOldForceCarrierLocal432,actualOldForceCarrierBareCheck432]

/-- One and only one collar alternative for a fixed actual p.
Summing Wilson plus actual selected collar alternative yields
the literal true normalized original force-density hit. -/
def actualOldSelectedCollarCarrier432 (p:OldPlaquetteIndex n):ActualOldForceCarrier432 D p:=
  if hp:actualOldStartupTouched432 D.flags p then .exceptionalCollar hp else .goodCollar hp

theorem actualOldSelectedCarrierExact432(R:LinkRotation n)(β:ℝ)
    (p:OldPlaquetteIndex n)(U:Config n)
    (hw:Along R.flow (actualOldWilsonFactor432 β p) U)
    (hk:Along R.flow (actualOldCollarFactor432 p) U)
    (hgood:¬actualOldStartupTouched432 D.flags p→actualOldCollarFactor432 p U≠0):
    actualOldForceCarrierLocal432 (D:=D) R β p U .wilson*
      actualOldForceCarrierBareCheck432 (D:=D) R β p U .wilson+
    actualOldForceCarrierLocal432 R β p U (actualOldSelectedCollarCarrier432 (D:=D) p)*
      actualOldForceCarrierBareCheck432 R β p U (actualOldSelectedCollarCarrier432 (D:=D) p)=
      actualOldStartupNormDensityHit R β p U:=by
  rw [actualOldForceCarrierWilsonExact432,actualOldForceCarrierCollarExact432 _ _ _ _ _ _ hgood,
    actualOldNormDensityHitSplit432 R β p U hw hk]
  · ring
  · unfold actualOldSelectedCollarCarrier432
    split <;> simp

end
end XuGap.ActualMicroscopicRowsU01
