import ActualOldLaterSelectedGroupPrice432
import ActualOldOccupiedGuardedPriorBasisPrice432
import ActualOldLaterSelectedPhysicalRoleOutputWeight432

/-! The original occupied E eligibility includes selected
open/send/accept decorations. A fixed prior bank is exact
only if these complete per-copy guard/variant reads agree
across all allowed chosen assignments of that component.
This receiver permits the actual guarded prior inside EACH
literal numbered j,A,C,d contribution. The same common
per-basis positive bank still bounds the whole one-cs read.
No extra scalar or Gaussian law. Source-only. -/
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
variable (roles:List Role)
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


variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)


variable (T:∀j:Fin Lw.count,∀A C:Basis,
    ActualOldLaterInheritedWickAssignment432 W0 A C→Chart→Prior)

def actualOldLaterSelectedAssignmentGuardedDirectRead432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart):ℂ:=
  ∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
    ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      if allowed I cs j A C d then
        actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
          (W z) (T j A C d z) roles odd I h cs (Lw.word j z) A C (divisor z) (V z)
          (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
            (ho z) (hc z) d))
      else 0

/-- Exact old fixed bank is the special case only with the
genuine complete common guarded prior read. No inference
from the fact that all assignments belong to one Γ. -/
theorem actualOldLaterAssignmentGuardedDirectRead_common432
    (T0:Chart→Prior)(odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart)
    (hCommon:∀j A C d,allowed I cs j A C d→T j A C d z=T0 z):
    actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles W0 W agree ho hc
      Lw allowed T odd h divisor V I cs out z=
    actualOldLaterSelectedGroupDirectRead432 D SLog mult roles T0 W0 W agree ho hc Lw allowed
      odd h divisor V I cs out z:=by
  unfold actualOldLaterSelectedAssignmentGuardedDirectRead432 actualOldLaterSelectedGroupDirectRead432
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro d _
  by_cases he:allowed I cs j A C d
  · simp [he,hCommon j A C d he]
  · simp [he]

/-- Pointwise exact one-cs positive price with every original
chosen decoration-specific guarded prior. hPrior supplied by
actual guarded E/K common basis price per assignment (including
bounded offcap extension as needed). No sup of signed sum. -/
theorem actualOldLaterAssignmentGuardedDirectRead_bound432
    (odd:Mark→Bool)(h:ℝ)(hh:0<h)
    (divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=roles.length)
    (hPrior:∀j A C d z,∀i:Fin roles.length,∀J B,
      ‖actualOutputCoefficient B (actualOldLaterPhysicalRoleEntry432 D SLog mult
        (T j A C d z) (roles.get i) J)‖≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ J B)
    (divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z B,‖actualOutputCoefficient B (V z)‖≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart):
    ‖actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles W0 W agree ho hc
      Lw allowed T odd h divisor V I cs out z‖≤
    actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp I cs out:=by
  classical
  have hOne:∀j A C d,
      ‖actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
        (W z) (T j A C d z) roles odd I h cs (Lw.word j z) A C (divisor z) (V z)
        (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
          (ho z) (hc z) d))‖≤
      actualOldLaterNextBasisEnvelope432 W0 A C h
        (actualOldInheritedChosenBasisPrice432 p I cs A)
        (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
        divPrice gPrice wo wp d out:=by
    intro j A C d
    apply actualOldLaterPhysicalRoleBasisEnvelope_bound432 D SLog mult roles
      (T j A C d) W0 W agree ho hc A C odd I h hh cs (Lw.word j) divisor V _ _
      divPrice gPrice
    · intro z
      unfold actualOldLaterPhysicalRoleChoice432
      apply actualOldInheritedChosenBasisPrice_bound432 odd _ p (by simpa using hlen)
      intro i J B
      simpa only [List.get_map] using hPrior j A C d z ⟨i.val,by simpa using i.isLt⟩ J B
    · intro z
      simp only [map_smul,smul_eq_mul,norm_mul,Lw.rawEq]
      exact mul_le_mul_of_nonneg_right (Lw.priceBound j z) (norm_nonneg _)
    · exact hDiv
    · exact hG
    · exact hoo
    · exact hcp
  unfold actualOldLaterSelectedAssignmentGuardedDirectRead432 actualOldLaterSelectedGroupBasisBank432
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
  by_cases he:allowed I cs j A C d
  · simpa [he] using hOne j A C d
  · simp only [he,if_false,norm_zero]
    exact (norm_nonneg _).trans (hOne j A C d)

/-- The assignment-specific guarded prior is still FIXED under
the letter weighting h→1. This is literal existing termwise
actual Wick identity applied to each same decorated source,
so no global unmasked d-sum used. -/
theorem actualOldLaterAssignmentGuardedDirectRead_weight432
    (odd:Mark→Bool)(h:ℝ)(hh:0<h)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart):
    actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles W0 W agree ho hc
      Lw allowed T odd h divisor (fun z=>actualExteriorLetterWeightMap (h:ℂ) (V z)) I cs out z=
      (h:ℂ)^out.card*actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles
        W0 W agree ho hc Lw allowed T odd 1 divisor V I cs out z:=by
  classical
  unfold actualOldLaterSelectedAssignmentGuardedDirectRead432
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro C _
  apply Finset.sum_congr rfl
  intro d _
  by_cases he:allowed I cs j A C d
  · simpa [he] using actualOldLaterPhysicalRoleOneAssignmentWeight432 D SLog mult roles
      (T j A C d) W0 W agree ho hc Lw odd h hh divisor V I out z cs j A C d
  · simp [he]

end
end Step17Source.Occupied.Marked