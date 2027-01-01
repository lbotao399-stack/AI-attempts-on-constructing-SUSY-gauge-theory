import ActualOldLaterNextOutputBasisBank432
import ActualOldInheritedChosenBasisWeightedMass432

/-! Weighted physical mass of the explicit NEXT common output-basis bank,
summed over every physical output basis AND carried external
mark subset BEFORE any signed current coefficient or next
chart integration. The same actual fixed original finite
selected roster, current O/C caps and genuine graph per-basis
price are prerequisites. ρ is the absolute h r_L radius
(or any larger physical radius), not relative r_L, and need not be ≤1. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{E S K Mark Chart:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D:ActualOldStartupFlagGeometry432 (n:=N.val))
variable (R:ActualOldSelectedComponentRoster432 (N:=N)(M:=M) D E S mult)
variable (P:ActualOldMergedSelectedKRoster432 D K)
variable (O:ActualOldChronologicalInheritedOrder432 D R P)
variable (W0:ActualOldResolvedWick432 N M Read)
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
local instance (i:K0)(j:Out):Fintype (OP.Path i j):=OP.finite i j
local instance (i j:K0):Fintype (CP.Path i j):=CP.finite i j
local instance (A C:Basis):
    Fintype (ActualOldLaterInheritedWickAssignment432 W0 A C):=by
  let key:=actualOldLaterInheritedThreeListKey432 A C
  letI (i:Fin _):Fintype (OpenOccurrence key OP i):=by
    letI : ∀out:Out,Fintype (OP.Path (key i) out):=fun out=>OP.finite (key i) out
    infer_instance
  letI (i:Fin _)(j:K0):Fintype (CP.Path (key i) j):=CP.finite (key i) j
  unfold ActualOldLaterInheritedWickAssignment432 ActualPhysicalAssignment
  infer_instance

theorem actualOldLaterNextChosenTreeWordEnvelopeWeightedMass432
    (h s b ρ:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)(hρ:0<ρ)(hAbs:h*s+2*Real.sqrt b≤ρ)
    (p:List (Finset Mark→Basis→ℝ))(hPos:∀F∈p,∀J A,0≤F J A)
    (divPrice:ℝ)(hDiv:0≤divPrice)(gPrice:Finset Out→ℝ)(hG:∀B,0≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (raw:List (SignedSlot (Slot N.val)))(wordPrice:ℝ)(hWord:0≤wordPrice):
    (∑A:Basis,∑C:Basis,∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      ∑out:Finset Out,actualOldLaterNextBasisEnvelope432 W0 A C h
        (actualOldInheritedChosenBasisPrice432 p I cs A)
        (wordPrice*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol raw)‖)
        divPrice gPrice wo wp d out)≤
      divPrice*(∑B:Finset Out,gPrice B)*
      actualOldPositivePartitionChoice432 (p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)) I cs*
      (wordPrice*(ρ+1/(2*ρ))^raw.length):=by
  classical
  let r:=h*s+2*Real.sqrt b
  let oldPrice:=actualOldInheritedChosenBasisPrice432 p I cs
  let compPrice:=fun C:Basis=>wordPrice*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol raw)‖
  have hr:0≤r:=by dsimp [r];positivity
  have hOldSum:(∑A:Basis,r^A.card*oldPrice A)≤
    actualOldPositivePartitionChoice432 (p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)) I cs:=by
    refine le_trans (Finset.sum_le_sum ?_) (actualOldInheritedChosenBasisPrice_weightedMass432 ρ hρ.le p hPos I cs)
    intro A _
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hAbs _)
      (actualOldInheritedChosenBasisPrice_nonneg432 p hPos I cs A)
  have hCompSum:(∑C:Basis,r^C.card*compPrice C)≤wordPrice*(ρ+1/(2*ρ))^raw.length:=by
    calc
      _≤∑C:Basis,ρ^C.card*compPrice C:=by
        apply Finset.sum_le_sum
        intro C _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hAbs _)
          (mul_nonneg hWord (norm_nonneg _))
      _≤_:=by
        unfold compPrice
        simp_rw [mul_left_comm _ wordPrice]
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hWord
        have h:=actualComparisonCanonicalRadius432 (F:=Slot N.val) ρ hρ raw
        simpa [actualInputExteriorRadius] using h
  have hDivGraph:0≤divPrice*(∑B:Finset Out,gPrice B):=
    mul_nonneg hDiv (Finset.sum_nonneg fun B _=>hG B)
  calc
    _≤∑A:Basis,∑C:Basis,
      oldPrice A*compPrice C*divPrice*(∑B:Finset Out,gPrice B)*r^(A.card+C.card):=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro C _
      exact actualOldLaterNextBasisEnvelope_mass432 W0 A C h s b hh hb
        (oldPrice A) (compPrice C) divPrice (actualOldInheritedChosenBasisPrice_nonneg432 p hPos I cs A)
        (mul_nonneg hWord (norm_nonneg _)) hDiv gPrice hG wo wp hwo hwp hopen hpair
    _=divPrice*(∑B:Finset Out,gPrice B)*
      (∑A:Basis,r^A.card*oldPrice A)*(∑C:Basis,r^C.card*compPrice C):=by
      simp_rw [pow_add,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro C _
      ring
    _≤_:=mul_le_mul (mul_le_mul_of_nonneg_left hOldSum hDivGraph) hCompSum
      (Finset.sum_nonneg fun C _=>mul_nonneg (pow_nonneg hr _) (mul_nonneg hWord (norm_nonneg _)))
      ((mul_nonneg hDivGraph
        (Finset.sum_nonneg fun A _=>mul_nonneg (pow_nonneg hr _)
          (actualOldInheritedChosenBasisPrice_nonneg432 p hPos I cs A))).trans
        (mul_le_mul_of_nonneg_left hOldSum hDivGraph))

theorem actualOldLaterNextOutputBasisBankWeightedMass_bound432
    (rmark h s b ρ:ℝ)(hrmark:0≤rmark)(hh:0<h)(hb:0<b)(hs:0≤s)(hρ:0<ρ)(hAbs:h*s+2*Real.sqrt b≤ρ)
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=O.keys.length)
    (hPos:∀F∈p,∀J A,0≤F J A)
    (divPrice:ℝ)(hDiv:0≤divPrice)(gPrice:Finset Out→ℝ)(hG:∀B,0≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (z0:Chart):
    (∑I:Finset Mark,rmark^I.card*
      (∑out:Finset Out,actualOldLaterNextOutputBasisBank432 D R P O W0 Lw
        h p divPrice gPrice wo wp I out))≤
      divPrice*(∑B:Finset Out,gPrice B)*
      ((p.map (fun F=>actualOldPositiveExternalNorm432 rmark (fun I=>∑A:Basis,ρ^A.card*F I A))).prod)*
      (∑j:Fin Lw.count,Lw.price j*(ρ+1/(2*ρ))^(Lw.raw j).length):=by
  classical
  let pm:=p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)
  let q:=fun j:Fin Lw.count=>Lw.price j*(ρ+1/(2*ρ))^(Lw.raw j).length
  let c0:=divPrice*(∑B:Finset Out,gPrice B)
  let cs:=actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) O.keys.length
  let read:=fun I ch (j:Fin Lw.count) (A C:Basis)
      (d:ActualOldLaterInheritedWickAssignment432 W0 A C)(out:Finset Out)=>
    actualOldLaterNextBasisEnvelope432 W0 A C h
      (actualOldInheritedChosenBasisPrice432 p I ch A)
      (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
      divPrice gPrice wo wp d out
  have hp:∀F∈pm,∀I,0≤F I:=by
    intro F hF I
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hF
    exact Finset.sum_nonneg fun A _=>mul_nonneg (pow_nonneg hρ.le _) (hPos f hf I A)
  have h0:0≤c0:=mul_nonneg hDiv (Finset.sum_nonneg fun B _=>hG B)
  have hq:0≤∑j:Fin Lw.count,q j:=Finset.sum_nonneg fun j _=>
    mul_nonneg ((norm_nonneg _).trans (Lw.priceBound j z0)) (by positivity)
  have hOne:∀I ch,
      (∑out:Finset Out,∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
        ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,read I ch j A C d out)≤
      c0*actualOldPositivePartitionChoice432 pm I ch*(∑j:Fin Lw.count,q j):=by
    intro I ch
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have he:(∑out:Finset Out,∑A:Basis,∑C:Basis,
        ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,read I ch j A C d out)=
      ∑A:Basis,∑C:Basis,∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
        ∑out:Finset Out,read I ch j A C d out:=by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro A _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro C _
      rw [Finset.sum_comm]
    rw [he]
    exact actualOldLaterNextChosenTreeWordEnvelopeWeightedMass432 W0 h s b ρ hh hb hs hρ hAbs
      p hPos divPrice hDiv gPrice hG wo wp hwo hwp hopen hpair I ch (Lw.raw j)
      (Lw.price j) ((norm_nonneg _).trans (Lw.priceBound j z0))
  have hRoster:∀I,
      (∑out:Finset Out,((cs.map (fun ch=>∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
        ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,read I ch j A C d out)).sum))≤
      c0*((cs.map (actualOldPositivePartitionChoice432 pm I)).sum)*(∑j:Fin Lw.count,q j):=by
    intro I
    induction cs with
    | nil=>simp
    | cons ch cs ih=>
      simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,mul_add,add_mul]
      exact add_le_add (hOne I ch) ih
  unfold actualOldLaterNextOutputBasisBank432
  calc
    _≤∑I:Finset Mark,rmark^I.card*(c0*
      ((cs.map (actualOldPositivePartitionChoice432 pm I)).sum)*(∑j:Fin Lw.count,q j)):=by
      apply Finset.sum_le_sum
      intro I _
      apply mul_le_mul_of_nonneg_left (hRoster I) (pow_nonneg hrmark _)
    _=c0*actualOldPositiveExternalNorm432 rmark (actualOldPositivePartitionMass432 pm)*
      (∑j:Fin Lw.count,q j):=by
      unfold actualOldPositiveExternalNorm432
      simp_rw [actualOldPositivePartitionMass_choiceSum432,show pm.length=O.keys.length by simpa [pm] using hlen]
      simp_rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro I _
      ring
    _≤_:=mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (actualOldPositivePartitionNormBound432 rmark hrmark pm hp) h0) hq


end
end Step17Source.Occupied.Marked
