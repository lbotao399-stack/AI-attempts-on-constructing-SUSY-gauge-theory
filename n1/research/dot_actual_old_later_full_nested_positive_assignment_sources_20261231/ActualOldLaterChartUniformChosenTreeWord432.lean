import ActualOldLaterChartUniformAllBasis432
import ActualOldInheritedChosenBasisEnvelope432

/-! Current later physical assignment true pre-sum across
charts: a common per-basis price at each genuine prior
selected occurrence yields a per-basis price for one actual
external split tree. A true chosen whole comparison word has
the same structural raw word across charts. After summing
all current physical bases/assignments, no exchange of sup
and signed sum is used. -/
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

theorem actualOldLaterChartUniformChosenTreeWord_bound432
    (odd:Mark→Bool)(I:Finset Mark)(h s b:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)
    (hr1:h*s+2*Real.sqrt b≤1)
    (choices:List (Finset Mark×Finset Mark))
    (u:Chart→ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (rawWord:List (SignedSlot (Slot N.val)))(hWord:∀z,(u z).term.2=rawWord)
    (divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=O.keys.length)
    (hPos:∀F∈p,∀J A,0≤F J A)
    (hPrior:∀z,∀i:Fin O.keys.length,∀J A,
      ‖actualOutputCoefficient A ((T z).entry D R P (O.keys.get i) J)‖≤
        p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ J A)
    (wordPrice divPrice graphPrice:ℝ)
    (hWordPrice:∀z,‖(u z).term.1‖≤wordPrice)
    (hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z,actualExteriorL1 (G z)≤graphPrice)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)
    (wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (chooseChart:∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→Chart)(z0:Chart):
    (∑A:Basis,∑C:Basis,∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      actualExteriorL1 (actualOldLaterInheritedMarkAssignedVector432 D R P O
        (T (chooseChart A C d)) (W (chooseChart A C d)) odd I h choices (u (chooseChart A C d))
        A C (divisor (chooseChart A C d)) (G (chooseChart A C d))
        (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
          (ho (chooseChart A C d)) (hc (chooseChart A C d)) d)))≤
      divPrice*graphPrice*
      actualOldPositivePartitionChoice432 (p.map (fun F J=>∑A:Basis,F J A)) I choices*
      (wordPrice*(3/2:ℝ)^rawWord.length):=by
  classical
  let r:=h*s+2*Real.sqrt b
  let oldPrice:=actualOldInheritedChosenBasisPrice432 p I choices
  let compPrice:=fun C:Basis=>wordPrice*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol rawWord)‖
  have hOld:∀z A,‖actualOutputCoefficient A
      (actualOldChronologicalInheritedChoice432 odd (O.keys.map ((T z).entry D R P)) I choices)‖≤oldPrice A:=by
    intro z A
    apply actualOldInheritedChosenBasisPrice_bound432 odd _ p (by simpa using hlen)
    intro i J B
    simpa only [List.get_map] using hPrior z ⟨i.val,by simpa using i.isLt⟩ J B
  have hComp:∀z C,‖actualOutputCoefficient C ((u z).term.1 • actualComparisonCanonicalSymbol (u z).term.2)‖≤compPrice C:=by
    intro z C
    simp only [map_smul,smul_eq_mul,norm_mul,hWord]
    exact mul_le_mul_of_nonneg_right (hWordPrice z) (norm_nonneg _)
  have hA:=actualOldLaterChartUniformAllBasis_bound432 D R P O T W0 W agree ho hc
    odd I h s b hh hb choices u divisor G oldPrice compPrice divPrice graphPrice
    hOld hComp hDiv hG wo wp hoo hcp hopen hpair chooseChart z0
  have hr:0≤r:=by dsimp [r];positivity
  have hWordNonneg:0≤wordPrice:=(norm_nonneg _).trans (hWordPrice z0)
  have hdiv:0≤divPrice:=(norm_nonneg _).trans (hDiv z0)
  have hg:0≤graphPrice:=(actualExteriorL1_nonneg _).trans (hG z0)
  have hOldSum:(∑A:Basis,r^A.card*oldPrice A)≤
    actualOldPositivePartitionChoice432 (p.map (fun F J=>∑A:Basis,F J A)) I choices:=by
    refine le_trans (Finset.sum_le_sum ?_) (actualOldInheritedChosenBasisPrice_mass432 p hPos I choices)
    intro A _
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr1)
      (actualOldInheritedChosenBasisPrice_nonneg432 p hPos I choices A)
  have hCompSum:(∑C:Basis,r^C.card*compPrice C)≤wordPrice*(3/2:ℝ)^rawWord.length:=by
    calc
      _≤∑C:Basis,compPrice C:=by
        apply Finset.sum_le_sum
        intro C _
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hr hr1)
          (mul_nonneg hWordNonneg (norm_nonneg _))
      _≤_:=by
        unfold compPrice
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ hWordNonneg
        have h:=actualComparisonCanonicalRadius432 (F:=Slot N.val) 1 (by norm_num) rawWord
        simpa [actualInputExteriorRadius] using h
  exact hA.trans (mul_le_mul (mul_le_mul_of_nonneg_left hOldSum (mul_nonneg hdiv hg))
    hCompSum (Finset.sum_nonneg fun C _=>mul_nonneg (pow_nonneg hr _) (mul_nonneg hWordNonneg (norm_nonneg _)))
    ((mul_nonneg (mul_nonneg hdiv hg)
      (Finset.sum_nonneg fun A _=>mul_nonneg (pow_nonneg hr _)
        (actualOldInheritedChosenBasisPrice_nonneg432 p hPos I choices A))).trans
      (mul_le_mul_of_nonneg_left hOldSum (mul_nonneg hdiv hg))))

end
end Step17Source.Occupied.Marked
