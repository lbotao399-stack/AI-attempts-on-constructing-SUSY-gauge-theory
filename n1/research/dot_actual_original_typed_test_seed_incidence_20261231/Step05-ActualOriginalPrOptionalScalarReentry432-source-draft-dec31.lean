import Step05ActualFirstRawDefaultOptionalScalarReentry432
import OriginalActualGeneratedComponentIntegrated851

/-! Actual optional counterpart of the SAME original mandatory Pr
physical value, including genuine q/broad-chart labels. The source
kind/anchors and selected owner sites determine required status.
Physical likelihood/energy/determinant remain their own constructors.
No second profile evaluator, no new eligibility or q representative. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.NativeSchwartz XuGap.ActualGeneratedMandatorySplit851
  XuGap.ActualGeneratedComponentIntegrated851
open scoped BigOperators
variable {Y Seed F B C K A H Fr De Tag Pr Z:Type*}
  [PseudoMetricSpace Y][Fintype Y][Fintype Seed][Fintype F][Fintype B]
  [Fintype C][Fintype K][Fintype A][Fintype H][Fintype De][Fintype Tag][Fintype Pr][DecidableEq C]

variable (G:ActualOwnerGeometry (Y:=Y) (Seed:=Seed) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (Fr:=Fr) (De:=De) (Tag:=Tag) (Pr:=Pr))
variable (V:ActualOwnerValues (Z:=Z) (F:=F) (B:=B) (C:=C) (K:=K)
  (A:=A) (H:=H) (De:=De) (Tag:=Tag) (Pr:=Pr))

/-- This matches the exact original mandatory physical .profile
constructor, even for a nontrivial actual q guard. The concrete
selected q eligibility and reference frame remain actual source. -/
theorem actualOriginalPrMandatoryValue_eq432 (β:ℂ)(z:Z)(p:Pr):
    actualMandatoryValue G V β (.inr (.inr (.inr p))) z=V.profile z p:=by
  rfl

def actualOriginalPrRequired432 (p:Pr):Prop:=
  ∃s:Seed,originalFullMandatoryNear851 G.sites G.r G.kindPr G.anchorsPr p s

/-- Eligibility belongs to the already-selected original K/B/q
variant. On the permitted protected default role, optional
value-minus-one uses SAME original Pr value. For regular Haar,
this direct ratio-minus-one is used on the genuine outer plateau
only; the original protected logarithm is retained elsewhere. -/
def actualOriginalPrOptionalScalar432
    (eligible:Pr→Prop)(protector:Z→Pr→ℂ)(z:Z)(p:Pr):ℂ:=by
  classical
  exact if eligible p ∧ ¬actualOriginalPrRequired432 G p
    then actualFirstOptionalDefault432 (V.profile z p) (protector z p) else 0

theorem actualOriginalPrOptionalRequiredZero432
    (eligible:Pr→Prop)(protector:Z→Pr→ℂ)(z:Z)(p:Pr)
    (h:actualOriginalPrRequired432 G p):
    actualOriginalPrOptionalScalar432 G V eligible protector z p=0:=by
  simp [actualOriginalPrOptionalScalar432,h]

theorem actualOriginalPrOptionalDelta432
    (eligible:Pr→Prop)(protector:Z→Pr→ℂ)(z w:Z)(p:Pr)
    (he:eligible p)(hr:¬actualOriginalPrRequired432 G p):
    ‖actualOriginalPrOptionalScalar432 G V eligible protector z p-
      actualOriginalPrOptionalScalar432 G V eligible protector w p‖≤
    ‖V.profile z p-V.profile w p‖*‖protector z p‖+
      ‖V.profile w p-1‖*‖protector z p-protector w p‖:=by
  classical
  simp only [actualOriginalPrOptionalScalar432,he,hr,and_self,if_true,actualFirstOptionalDefault432]
  have h:(V.profile z p-1)*protector z p-(V.profile w p-1)*protector w p=
      (V.profile z p-V.profile w p)*protector z p+
      (V.profile w p-1)*(protector z p-protector w p):=by ring
  rw [h]
  simpa only [norm_mul] using norm_add_le
    ((V.profile z p-V.profile w p)*protector z p)
    ((V.profile w p-1)*(protector z p-protector w p))

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOriginalPrMandatoryValue_eq432
#print axioms Step17Source.Occupied.Marked.actualOriginalPrOptionalDelta432
