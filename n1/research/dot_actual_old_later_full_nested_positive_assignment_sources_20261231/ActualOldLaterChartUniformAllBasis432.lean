import ActualOldLaterChartUniformAssignment432

/-! Actual later physical pre-sum with a chart chosen
independently AFTER every true old/comparison basis and
current Wick assignment. One common full original O/C
physical path envelope restricts to each injective branch
key. The old and comparison per-basis numerical prices also
bound every chart before summing these labels. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851 XuGap.ActualWickPhysicalKey851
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

theorem actualOldLaterChartUniformAllBasis_bound432
    (odd:Mark→Bool)(I:Finset Mark)(h s b:ℝ)(hh:0<h)(hb:0<b)
    (choices:List (Finset Mark×Finset Mark))
    (u:Chart→ActualOldDuhamelReadWord432 (Slot N.val) Read)
    (divisor:Chart→ℂ)(G:Chart→OldInheritedExt432 M.val)
    (oldPrice compPrice:Basis→ℝ)(divPrice graphPrice:ℝ)
    (hOld:∀z A,‖actualOutputCoefficient A
      (actualOldChronologicalInheritedChoice432 odd (O.keys.map ((T z).entry D R P)) I choices)‖≤oldPrice A)
    (hComp:∀z C,‖actualOutputCoefficient C ((u z).term.1 • actualComparisonCanonicalSymbol (u z).term.2)‖≤compPrice C)
    (hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z,actualExteriorL1 (G z)≤graphPrice)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)
    (wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (hopen:∀i,∑j:Out,∑p,wo i j p≤s)(hpair:∀i,∑j:K0,∑p,wp i j p≤b)
    (chooseChart:∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→Chart)(z0:Chart):
    let r:=h*s+2*Real.sqrt b
    (∑A:Basis,∑C:Basis,∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      actualExteriorL1 (actualOldLaterInheritedMarkAssignedVector432 D R P O
        (T (chooseChart A C d)) (W (chooseChart A C d)) odd I h choices (u (chooseChart A C d))
        A C (divisor (chooseChart A C d)) (G (chooseChart A C d))
        (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
          (ho (chooseChart A C d)) (hc (chooseChart A C d)) d)))≤
      divPrice*graphPrice*(∑A:Basis,r^A.card*oldPrice A)*(∑C:Basis,r^C.card*compPrice C):=by
  classical
  intro r
  calc
    _≤∑A:Basis,∑C:Basis,oldPrice A*compPrice C*divPrice*graphPrice*r^(A.card+C.card):=by
      apply Finset.sum_le_sum
      intro A _
      apply Finset.sum_le_sum
      intro C _
      let key:=actualOldLaterInheritedThreeListKey432 A C
      let wO:=fun i (p:OpenOccurrence key OP i)=>wo (key i) p.1 p.2
      let wP:=fun i j (p:CP.Path (key i) (key j))=>wp (key i) (key j) p
      apply actualOldLaterChartUniformAssignment_bound432 D R P O T W0 W agree ho hc A C
        odd I h s b hh hb choices u divisor G (oldPrice A) (compPrice C) divPrice graphPrice
        (fun z=>hOld z A) (fun z=>hComp z C) hDiv hG wO wP
      · intro z i p
        exact hoo z (key i) p.1 p.2
      · intro z i j p
        exact hcp z (key i) (key j) p
      · intro i
        change (∑p:Σ j:Out,OP.Path (key i) j,wo (key i) p.1 p.2)≤s
        rw [Fintype.sum_sigma]
        exact hopen (key i)
      · intro i
        exact (actualFullTargetRestrictedSum key (fun i j p=>wp (key i) j p)
          (fun i j p=>(norm_nonneg _).trans (hcp z0 (key i) j p)) i).trans (hpair (key i))
      · exact chooseChart A C
      · exact z0
    _=_:=by
      simp_rw [pow_add,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A _
      apply Finset.sum_congr rfl
      intro C _
      ring

end
end Step17Source.Occupied.Marked
