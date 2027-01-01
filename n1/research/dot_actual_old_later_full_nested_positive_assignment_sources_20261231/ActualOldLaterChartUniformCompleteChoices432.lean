import ActualOldLaterChartUniformChosenTreeWord432

/-! Full finite common-chart-supremum later marked branch:
all true external subset choices, whole Duhamel word labels,
old/comparison bases and current assigned paths retain their
own permitted chart. Actual common per-basis prior prices
and per-word/common path prices are the real source inputs.
No positive norm after a signed sum is substituted for this. -/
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
variable (T:Chart→ActualOldChronologicalInheritedBank432 (N:=N)(E:=E)(S:=S)(K:=K)(Mark:=Mark)(mult:=mult))
variable (W0:ActualOldResolvedWick432 N M Read)(W:Chart→ActualOldResolvedWick432 N M Read)
variable (agree:Chart→Read→Prop)
variable (ho:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedOpen432 N M W0).reads
    (actualOldResolvedOpen432 N M (W z)).reads (agree z))
variable (hc:∀z,ActualFinitePathReadAgreement432 (actualOldResolvedPair432 N M W0).reads
    (actualOldResolvedPair432 N M (W z)).reads (agree z))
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

/-- Original fixed selected Duhamel word list shape across
charts; multiplicities retained by true Fin position. -/
structure ActualOldCommonChartDuhamelWords432 where
  count:ℕ
  word:Fin count→Chart→ActualOldDuhamelReadWord432 (Slot N.val) Read
  raw:Fin count→List (SignedSlot (Slot N.val))
  rawEq:∀i z,(word i z).term.2=raw i
  price:Fin count→ℝ
  priceBound:∀i z,‖(word i z).term.1‖≤price i

variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
local notation "Choice" => List (Finset Mark×Finset Mark)

def actualOldLaterChartCompleteChoicePreSum432
    (odd:Mark→Bool)(rmark h:ℝ)
    (divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (chooseChart:Finset Mark→Choice→Fin Lw.count→∀A C:Basis,
      ActualOldLaterInheritedWickAssignment432 W0 A C→Chart):ℝ:=
  ∑I:Finset Mark,rmark^I.card*
    (((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) O.keys.length).map
      (fun cs=>∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
        ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
          let z:=chooseChart I cs j A C d
          actualExteriorL1 (actualOldLaterInheritedMarkAssignedVector432 D R P O
            (T z) (W z) odd I h cs (Lw.word j z)
            A C (divisor z) (G z)
            (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
              (ho z) (hc z) d)))).sum)

theorem actualOldLaterChartCompleteChoicePreSum_bound432
    (odd:Mark→Bool)(rmark h s b:ℝ)(hrmark:0≤rmark)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hr1:h*s+2*Real.sqrt b≤1)
    (divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=O.keys.length)
    (hPos:∀F∈p,∀J A,0≤F J A)
    (hPrior:∀z,∀i:Fin O.keys.length,∀J A,
      ‖actualOutputCoefficient A ((T z).entry D R P (O.keys.get i) J)‖≤
        p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ J A)
    (divPrice graphPrice:ℝ)(hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z,actualExteriorL1 (G z)≤graphPrice)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (chooseChart:Finset Mark→Choice→Fin Lw.count→∀A C:Basis,
      ActualOldLaterInheritedWickAssignment432 W0 A C→Chart)(z0:Chart):
    actualOldLaterChartCompleteChoicePreSum432 D R P O T W0 W agree ho hc Lw
      odd rmark h divisor G chooseChart≤
      divPrice*graphPrice*
      ((p.map (fun F=>actualOldPositiveExternalNorm432 rmark (fun I=>∑A:Basis,F I A))).prod)*
      (∑j:Fin Lw.count,Lw.price j*(3/2:ℝ)^(Lw.raw j).length):=by
  classical
  let pm:=p.map (fun F I=>∑A:Basis,F I A)
  let c0:=divPrice*graphPrice
  let q:=fun j:Fin Lw.count=>Lw.price j*(3/2:ℝ)^(Lw.raw j).length
  let cs:=actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) O.keys.length
  have h0:0≤c0:=mul_nonneg ((norm_nonneg _).trans (hDiv z0)) ((actualExteriorL1_nonneg _).trans (hG z0))
  have hq:0≤∑j:Fin Lw.count,q j:=
    Finset.sum_nonneg fun j _=>mul_nonneg ((norm_nonneg _).trans (Lw.priceBound j z0)) (by positivity)
  have hp:∀F∈pm,∀I,0≤F I:=by
    intro F hF I
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hF
    exact Finset.sum_nonneg fun A _=>hPos f hf I A
  have hOne:∀I ch,
      (∑j:Fin Lw.count,∑A:Basis,∑C:Basis,∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
        let z:=chooseChart I ch j A C d
        actualExteriorL1 (actualOldLaterInheritedMarkAssignedVector432 D R P O
          (T z) (W z) odd I h ch (Lw.word j z) A C (divisor z) (G z)
          (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
            (ho z) (hc z) d)))≤
      c0*actualOldPositivePartitionChoice432 pm I ch*(∑j:Fin Lw.count,q j):=by
    intro I ch
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact actualOldLaterChartUniformChosenTreeWord_bound432 D R P O T W0 W agree ho hc
      odd I h s b hh hb hs hr1 ch (Lw.word j) (Lw.raw j) (Lw.rawEq j)
      divisor G p hlen hPos hPrior (Lw.price j) divPrice graphPrice
      (Lw.priceBound j) hDiv hG wo wp hoo hcp hopen hpair (chooseChart I ch j) z0
  unfold actualOldLaterChartCompleteChoicePreSum432
  calc
    _≤∑I:Finset Mark,rmark^I.card*(c0*
      ((cs.map (actualOldPositivePartitionChoice432 pm I)).sum)*(∑j:Fin Lw.count,q j)):=by
      apply Finset.sum_le_sum
      intro I _
      apply mul_le_mul_of_nonneg_left _ (pow_nonneg hrmark _)
      induction cs with
      | nil=>simp
      | cons ch cs ih=>
        simp only [List.map_cons,List.sum_cons,mul_add,add_mul]
        exact add_le_add (hOne I ch) ih
    _=c0*(actualOldPositiveExternalNorm432 rmark (actualOldPositivePartitionMass432 pm))*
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
