import ActualOldLaterPhysicalRoleBasisEnvelope432

/-! Construct a common NEXT OUTPUT-basis bank for one
complete original selected finite later physical role roster.
No startup owner-fiber for previously emitted K is assumed. The
input prior prices are per genuine occurrence, mark subset
and basis; the whole comparison word shape and graph basis
prices are common. This is an explicit source bank before
the actual connected support/root and integration prices. -/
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
local notation "Prior" => ActualOldChronologicalInheritedBank432
  (N:=N)(E:=E)(S:=Optional)(K:=K)(Mark:=Mark)(mult:=fun e=>mult (.inl e))
variable (roles:List Role)(T:Chart→Prior)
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

variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))

def actualOldLaterPhysicalRoleOutputBasisBank432
    (h:ℝ)(p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (I:Finset Mark)(out:Finset Out):ℝ:=
  ((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) roles.length).map
    (fun cs=>∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
      ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
        actualOldLaterNextBasisEnvelope432 W0 A C h
          (actualOldInheritedChosenBasisPrice432 p I cs A)
          (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
          divPrice gPrice wo wp d out)).sum

/-- Exact signed finite chosen-source read at the particular
held chart. All actual selected old external subset choices
and true region-word positions remain distinct, with current
actual transported assignment labels before the signed sum. -/
def actualOldLaterPhysicalRoleOutputBasisRead432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(out:Finset Out)(z:Chart):ℂ:=
  ((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) roles.length).map
    (fun cs=>∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
      ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
        actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
          (W z) (T z) roles odd I h cs (Lw.word j z) A C (divisor z) (V z)
          (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
            (ho z) (hc z) d)))).sum

theorem actualOldLaterPhysicalRoleOutputBasisBank_bound432
    (odd:Mark→Bool)(h:ℝ)(hh:0<h)
    (divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=roles.length)
    (hPrior:∀z,∀i:Fin roles.length,∀J A,
      ‖actualOutputCoefficient A (actualOldLaterPhysicalRoleEntry432 D SLog mult (T z) (roles.get i) J)‖≤
        p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ J A)
    (divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z B,‖actualOutputCoefficient B (V z)‖≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (I:Finset Mark)(out:Finset Out)(z:Chart):
    ‖actualOldLaterPhysicalRoleOutputBasisRead432 D SLog mult roles T W0 W agree ho hc Lw
      odd h divisor V I out z‖≤actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp I out:=by
  classical
  have hOne:∀cs j A C d,
      ‖actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
        (W z) (T z) roles odd I h cs (Lw.word j z) A C (divisor z) (V z)
        (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
          (ho z) (hc z) d))‖≤
      actualOldLaterNextBasisEnvelope432 W0 A C h
        (actualOldInheritedChosenBasisPrice432 p I cs A)
        (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
        divPrice gPrice wo wp d out:=by
    intro cs j A C d
    apply actualOldLaterPhysicalRoleBasisEnvelope_bound432 D SLog mult roles T W0 W agree ho hc A C
      odd I h hh cs (Lw.word j) divisor V _ _ divPrice gPrice
    · intro z
      unfold actualOldLaterPhysicalRoleChoice432
      apply actualOldInheritedChosenBasisPrice_bound432 odd _ p (by simpa using hlen)
      intro i J B
      simpa only [List.get_map] using hPrior z ⟨i.val,by simpa using i.isLt⟩ J B
    · intro z
      simp only [map_smul,smul_eq_mul,norm_mul,Lw.rawEq]
      exact mul_le_mul_of_nonneg_right (Lw.priceBound j z) (norm_nonneg _)
    · exact hDiv
    · exact hG
    · exact hoo
    · exact hcp
  unfold actualOldLaterPhysicalRoleOutputBasisRead432 actualOldLaterPhysicalRoleOutputBasisBank432
  induction (actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) roles.length) with
  | nil=>simp
  | cons cs css ih=>
    simp only [List.map_cons,List.sum_cons]
    refine (norm_add_le _ _).trans (add_le_add ?_ ih)
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro j _
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro A _
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro C _
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro d _
    exact hOne cs j A C d

end
end Step17Source.Occupied.Marked
