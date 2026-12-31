import ActualOldLaterInheritedAllBasisPreSum432
import ActualOldChronologicalInheritedPositivePartitionMass432
import ActualComparisonRegionProductRadius432

/-! Actual complete positive current branch at fixed one-law
chart. All true inherited external subset choices, actual
complete chosen Duhamel words, genuine old/comparison bases
and current Wick paths are summed BEFORE the signed output.
A single physical graph/log/divisor multiplies these choices.
This bound is for a FIXED original selected role/chart roster;
the actual complete physical connected-support price is
separate. No arbitrary factorization of the integration. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualThreeListCompleteWick851
open Step17Source.Occupied.HardTwo
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E S K Mark:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (T:ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W:ActualOldResolvedWick432 N M Read)
local notation "OP" => (actualOldResolvedOpen432 N M W).bank
local notation "CP" => (actualOldResolvedPair432 N M W).bank

theorem actualOldInputRadius_le_L1_of_le_one432
    {F0:Type}[Fintype F0][LinearOrder F0]
    (r:ℝ)(hr:0≤r)(hr1:r≤1)(F:ExteriorAlgebra ℂ (F0→₀ℂ)):
    actualInputExteriorRadius r F≤actualExteriorL1 F:=by
  unfold actualInputExteriorRadius actualExteriorL1
  apply Finset.sum_le_sum
  intro A _
  simpa only [one_mul] using
    mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr1) (norm_nonneg (actualOutputCoefficient A F))

def actualOldLaterCompleteChoicePreSum432
    (odd:Mark→Bool)(rmark h:ℝ)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)(d0:ℂ)(G:OldInheritedExt432 M.val):ℝ:=
  ∑I:Finset Mark,rmark^I.card*
    (((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) O.keys.length).map
      (fun cs=>((actualOldSelectedDuhamelReadWordRoster432 regions J).map
        (fun u=>actualOldLaterAllBasisAssignmentPreSum432 D R P O T W
          odd I h cs u d0 G)).sum)).sum)

theorem actualOldLaterOneChoiceRadiusLe432
    (odd:Mark→Bool)(I:Finset Mark)(h s b:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hr1:h*s+2*Real.sqrt b≤1)
    (hO:PathRow OP s)(hC:PathRow CP b)(hOw:weightGEOne OP)(hCw:weightGEOne CP)
    (choices:List (Finset Mark×Finset Mark))
    (u:ActualOldDuhamelReadWord432 (Slot N.val) Read)(d0:ℂ)
    (G:OldInheritedExt432 M.val):
    actualOldLaterAllBasisAssignmentPreSum432 D R P O T W odd I h choices u d0 G≤
      ‖d0‖*actualExteriorL1 G*
      actualExteriorL1 (actualOldChronologicalInheritedChoice432 odd
        (O.keys.map (T.entry D R P)) I choices)*
      (‖u.term.1‖*(3/2:ℝ)^u.term.2.length):=by
  let r:=h*s+2*Real.sqrt b
  have hr:0≤r:=by dsimp [r];positivity
  have h0:=actualOldLaterAllBasisAssignmentPreSum_bound432 D R P O T W odd I h s b hh hb hs
    hO hC hOw hCw choices u d0 G
  have hOld:=actualOldInputRadius_le_L1_of_le_one432 r hr hr1
    (actualOldChronologicalInheritedChoice432 odd (O.keys.map (T.entry D R P)) I choices)
  have hComp:actualInputExteriorRadius r (u.term.1 • actualComparisonCanonicalSymbol u.term.2)≤
      ‖u.term.1‖*(3/2:ℝ)^u.term.2.length:=by
    refine (actualOldInputRadius_le_L1_of_le_one432 r hr hr1 _).trans ?_
    rw [actualExteriorL1_smul']
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hz:=actualComparisonCanonicalRadius432 (F:=Slot N.val) 1 (by norm_num) u.term.2
    simpa [actualInputExteriorRadius,actualExteriorL1] using hz
  exact h0.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hOld
      (mul_nonneg (norm_nonneg _) (actualExteriorL1_nonneg _))) hComp
      (by unfold actualInputExteriorRadius;positivity)
      (by positivity))

/-- The actual entire current no-new-birth positive branch:
older marked source prices and literal whole comparison word
prices enter once; all current Wick assignments had already
been counted before the final signed sum. -/
theorem actualOldLaterCompleteChoicePreSum_bound432
    (odd:Mark→Bool)(rmark h s b:ℝ)(hrmark:0≤rmark)
    (hh:0<h)(hb:0<b)(hs:0≤s)(hr1:h*s+2*Real.sqrt b≤1)
    (hO:PathRow OP s)(hC:PathRow CP b)(hOw:weightGEOne OP)(hCw:weightGEOne CP)
    (regions:List (ActualOldSelectedDuhamelRegion432 (Slot N.val) Read))
    (J:Matrix (Slot N.val) (Slot N.val) ℂ)(d0:ℂ)(G:OldInheritedExt432 M.val)
    (p:List (Finset Mark→ℝ))(hlen:p.length=O.keys.length)
    (hp:∀i:Fin O.keys.length,∀I:Finset Mark,
      actualExteriorL1 (T.entry D R P (O.keys.get i) I)≤
        p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ I)
    (hPos:∀F∈p,∀I,0≤F I):
    actualOldLaterCompleteChoicePreSum432 D R P O T W odd rmark h regions J d0 G≤
      ‖d0‖*actualExteriorL1 G*
      (p.map (actualOldPositiveExternalNorm432 rmark)).prod*
      ((actualOldSelectedDuhamelReadWordRoster432 regions J).map
        (fun u=>‖u.term.1‖*(3/2:ℝ)^u.term.2.length)).sum:=by
  classical
  let w:=O.keys.map (T.entry D R P)
  let cs:=actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) O.keys.length
  let us:=actualOldSelectedDuhamelReadWordRoster432 regions J
  let q:=fun u:ActualOldDuhamelReadWord432 (Slot N.val) Read=>
    ‖u.term.1‖*(3/2:ℝ)^u.term.2.length
  let c0:ℝ:=‖d0‖*actualExteriorL1 G
  have hq:0≤(us.map q).sum:=by
    apply List.sum_nonneg
    intro x hx
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hx
    dsimp [q];positivity
  have hOne:∀I ch,((us.map (fun u=>actualOldLaterAllBasisAssignmentPreSum432 D R P O T W
      odd I h ch u d0 G)).sum)≤
      c0*actualExteriorL1 (actualOldChronologicalInheritedChoice432 odd w I ch)*(us.map q).sum:=by
    intro I ch
    induction us with
    | nil=>simp
    | cons u us ih=>
      simp only [List.map_cons,List.sum_cons,mul_add]
      exact add_le_add
        (actualOldLaterOneChoiceRadiusLe432 D R P O T W odd I h s b hh hb hs hr1
          hO hC hOw hCw ch u d0 G) ih
  have hSplit:∀I,((cs.map (fun ch=>((us.map (fun u=>
      actualOldLaterAllBasisAssignmentPreSum432 D R P O T W odd I h ch u d0 G)).sum))).sum)≤
      c0*((cs.map (fun ch=>actualExteriorL1
        (actualOldChronologicalInheritedChoice432 odd w I ch))).sum)*(us.map q).sum:=by
    intro I
    induction cs with
    | nil=>simp
    | cons ch cs ih=>
      simp only [List.map_cons,List.sum_cons,mul_add,add_mul]
      exact add_le_add (hOne I ch) ih
  have hMark:=actualOldInheritedAllPartitionMassBound432 odd rmark hrmark w p
    (by simpa [w] using hlen) (by simpa [w] using hp) hPos
  unfold actualOldLaterCompleteChoicePreSum432
  calc
    _≤ ∑I:Finset Mark,rmark^I.card*(c0*((cs.map (fun ch=>
        actualExteriorL1 (actualOldChronologicalInheritedChoice432 odd w I ch))).sum)*(us.map q).sum):=
      Finset.sum_le_sum fun I _=>mul_le_mul_of_nonneg_left (hSplit I) (pow_nonneg hrmark _)
    _=c0*(∑I:Finset Mark,rmark^I.card*((cs.map (fun ch=>
        actualExteriorL1 (actualOldChronologicalInheritedChoice432 odd w I ch))).sum))*(us.map q).sum:=by
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro I _
      ring
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMark (by dsimp [c0];positivity)) hq

end
end Step17Source.Occupied.Marked
