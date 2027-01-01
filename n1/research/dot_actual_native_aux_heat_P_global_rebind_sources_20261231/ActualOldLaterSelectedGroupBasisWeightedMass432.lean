import ActualOldLaterSelectedGroupPrice432
import ActualOldLaterNextOutputBasisBankWeightedMass432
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
variable {N M:ℕ+}{G E K Optional Mark Chart:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
local notation "Read" => OldPhysicalRead (N:=N)(M:=M)
variable (D SLog:PathMatrix G G)(mult:ActualStageExponentKey D SLog E→ℕ)
local notation "Role" => ActualOldComponentInheritedRole432 D SLog mult
variable (roles:List Role)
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

/-- Actual one-cs deterministic chronological cost, not the
all-cs mass duplicated once per marked group. The raw letter
radius rho is absolute and the true chosen prior partition is
retained. All support-bearing actual primitive prices are
already included in wo/wp and the genuine word and graph
basis prices. The next integrated seed/ratio factors are not
part of this product. -/
theorem actualOldLaterSelectedGroupBasisBankWeightedMass_bound432
    (h s b ρ:ℝ)(hh:0<h)(hb:0<b)(hs:0≤s)(hρ:0<ρ)(hAbs:h*s+2*Real.sqrt b≤ρ)
    (p:List (Finset Mark→Basis→ℝ))
    (hPos:∀F∈p,∀J A,0≤F J A)
    (divPrice:ℝ)(hDiv:0≤divPrice)(gPrice:Finset Out→ℝ)(hG:∀B,0≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hwo:∀i j p,0≤wo i j p)(hwp:∀i j p,0≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (z0:Chart)(I:Finset Mark)(ch:List (Finset Mark×Finset Mark)):
    (∑out:Finset Out,actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
        h p divPrice gPrice wo wp I ch out)≤
      divPrice*(∑B:Finset Out,gPrice B)*
      actualOldPositivePartitionChoice432
        (p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)) I ch*
      (∑j:Fin Lw.count,Lw.price j*(ρ+1/(2*ρ))^(Lw.raw j).length):=by
  classical
  let pm:=p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)
  let q:=fun j:Fin Lw.count=>Lw.price j*(ρ+1/(2*ρ))^(Lw.raw j).length
  let c0:=divPrice*(∑B:Finset Out,gPrice B)
  let read:=fun (j:Fin Lw.count) (A C:Basis)
      (d:ActualOldLaterInheritedWickAssignment432 W0 A C)(out:Finset Out)=>
    actualOldLaterNextBasisEnvelope432 W0 A C h
      (actualOldInheritedChosenBasisPrice432 p I ch A)
      (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
      divPrice gPrice wo wp d out
  change (∑out:Finset Out,∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
    ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,read j A C d out)≤
    c0*actualOldPositivePartitionChoice432 pm I ch*(∑j:Fin Lw.count,q j)
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he:(∑out:Finset Out,∑A:Basis,∑C:Basis,
      ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,read j A C d out)=
    ∑A:Basis,∑C:Basis,∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      ∑out:Finset Out,read j A C d out:=by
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

end
end Step17Source.Occupied.Marked
