import ActualOldLaterPhysicalRoleCharge432
import ActualOldOccupiedInheritedGuardedPrior432

/-! Exact original unmasked E/good/raw/principal/companion and
prior K outside/hard protection on the SAME actual chart.
A guarded prior inherits only its actual previous-bank grade;
no numerical profile test or rare support is bypassed. -/
noncomputable section
open scoped BigOperators
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualExteriorCoefficientRead851
open OriginalActualThreeListArgumentMatrices948
variable {N:ℕ+}{E K Optional Mark:Type*}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [Fintype Mark][LinearOrder Mark][LinearOrder (SignedSlot (Slot N.val))]
local notation "Prior"=>ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=mult)
local notation "Ext"=>OldInheritedExt432 N.val

theorem actualOldOccupiedERawCharge432(q:ZMod 4)(F:Ext)(hF:actualOldExteriorCharge432 actualOldSignedCharge432 q F)
    (good:Bool)(hard:ℝ):
    actualOldExteriorCharge432 actualOldSignedCharge432 q
      (actualOldOccupiedERaw432 good hard F):=by
  unfold actualOldOccupiedERaw432
  split
  · exact actualOldExteriorChargeSmul432 actualOldSignedCharge432 q _ F hF
  · exact actualOldExteriorChargeZero432 actualOldSignedCharge432 q

theorem actualOldOccupiedEPrincipalCharge432(q:ZMod 4)(F:Ext)
    (hF:actualOldExteriorCharge432 actualOldSignedCharge432 q F)(int hard:ℝ):
    actualOldExteriorCharge432 actualOldSignedCharge432 q
      (actualOldOccupiedEPrincipal432 int hard F):=by
  unfold actualOldOccupiedEPrincipal432
  split
  · exact actualOldExteriorChargeZero432 actualOldSignedCharge432 q
  · exact actualOldExteriorChargeSmul432 actualOldSignedCharge432 q _ F hF

theorem actualOldOccupiedESelectedCharge432(q:ZMod 4)(F:Ext)
    (hF:actualOldExteriorCharge432 actualOldSignedCharge432 q F)
    (v:ActualOldOccupiedEVariant432)(good:Bool)(hard int:ℝ):
    actualOldExteriorCharge432 actualOldSignedCharge432 q
      (actualOldOccupiedESelected432 v good hard int F):=by
  cases v
  · exact actualOldOccupiedERawCharge432 q F hF good hard
  · exact actualOldOccupiedEPrincipalCharge432 q F hF int hard
  · intro out hn
    by_contra hbad
    apply hn
    rw [actualOldOccupiedESelected432,map_sub]
    have h1:actualOutputCoefficient out (actualOldOccupiedERaw432 good hard F)=0:=by
      by_contra h;exact hbad (actualOldOccupiedERawCharge432 q F hF good hard out h)
    have h2:actualOutputCoefficient out (actualOldOccupiedEPrincipal432 int hard F)=0:=by
      by_contra h;exact hbad (actualOldOccupiedEPrincipalCharge432 q F hF int hard out h)
    simp [h1,h2]

theorem actualOldGuardedPriorECharge432(q:Mark→ZMod 4)(T:Prior)
    (R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))
    (hE:∀e,actualOldMarkedBankGrade432 q actualOldSignedCharge432 (T.oldE e))(e:Σe:E,Fin (mult e)):
    actualOldMarkedBankGrade432 q actualOldSignedCharge432 ((actualOldOccupiedGuardedPrior432 T R).oldE e):=
  fun I=>actualOldOccupiedESelectedCharge432 (∑i∈I,q i) (T.oldE e I) (hE e I)
    (R.variant e) (R.good e) (R.hardE e) (R.intE e)

theorem actualOldGuardedPriorKCharge432(q:Mark→ZMod 4)(T:Prior)
    (R:ActualOldOccupiedPriorGuard432 (E:=E)(K:=K)(mult:=mult))
    (hK:∀k,actualOldMarkedBankGrade432 q actualOldSignedCharge432 (T.oldK k))(k:K):
    actualOldMarkedBankGrade432 q actualOldSignedCharge432 ((actualOldOccupiedGuardedPrior432 T R).oldK k):=by
  intro I
  unfold actualOldOccupiedGuardedPrior432
  split
  · exact actualOldExteriorChargeSmul432 actualOldSignedCharge432 _ _ _ (hK k I)
  · exact actualOldExteriorChargeZero432 actualOldSignedCharge432 _

end
end Step17Source.Occupied.Marked
