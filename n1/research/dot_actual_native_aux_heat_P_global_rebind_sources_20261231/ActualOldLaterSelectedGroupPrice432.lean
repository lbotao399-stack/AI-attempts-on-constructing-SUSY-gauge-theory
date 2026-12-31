import ActualOldLaterSelectedGroupComponent432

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


variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)

/-- Per-chain positive price, not the entire all-cs bank
duplicated per group. Keep all current d as an overestimate
within THIS one actual original chosen external split. -/
def actualOldLaterSelectedGroupBasisBank432
    (_roles:List Role)(h:ℝ)(p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out):ℝ:=
  ∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
    ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      actualOldLaterNextBasisEnvelope432 W0 A C h
        (actualOldInheritedChosenBasisPrice432 p I cs A)
        (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
        divPrice gPrice wo wp d out

/-- Exact partition of the existing positive all-cs budget:
sum the per-chain bank once per true numbered chain.
No extra exponential factor from the number of groups. -/
theorem actualOldLaterSelectedGroupBasisBank_partition432
    (h:ℝ)(p:List (Finset Mark→Basis→ℝ))(divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (I:Finset Mark)(out:Finset Out):
    (((actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) roles.length).map
       (fun cs=>actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
        h p divPrice gPrice wo wp I cs out)).sum)=
    actualOldLaterPhysicalRoleOutputBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp I out:=rfl

def actualOldLaterSelectedGroupDirectRead432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart):ℂ:=
  ∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
    ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      if allowed I cs j A C d then
        actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
          (W z) (T z) roles odd I h cs (Lw.word j z) A C (divisor z) (V z)
          (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
            (ho z) (hc z) d))
      else 0

private theorem actualOldListSumSingle432 {T:Type}[DecidableEq T]
    (l:List T)(hn:l.Nodup)(x:T)(hx:x∈l)(f:T→ℂ):
    (l.map (fun y=>if y=x then f y else 0)).sum=f x:=by
  induction l with
  | nil=>simp at hx
  | cons y ys ih=>
    obtain ⟨hy,hys⟩:=List.nodup_cons.mp hn
    rcases List.mem_cons.mp hx with h|h
    · subst y
      have hz:(ys.map (fun y=>if y=x then f y else 0)).sum=0:=by
        apply List.sum_eq_zero
        intro c hc
        obtain ⟨y,hy',rfl⟩:=List.mem_map.mp hc
        have hne:y≠x:=fun he=>hy (he ▸ hy')
        simp [hne]
      simp [hz]
    · have hyx:y≠x:=fun he=>hy (he.symm ▸ h)
      simp [hyx,ih hys h]

/-- The actual fixed-chain mask reduces exactly to the single
chosen branch sum because the actual full subset roster is
Nodup. This identifies the per-chain price with the physical
selected signed source, not a synthetic group. -/
theorem actualOldLaterSelectedGroupBasisRead_direct432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (hcs:cs∈actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) roles.length)
    (out:Finset Out)(z:Chart):
    actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
      odd h divisor V I cs out z=
    actualOldLaterSelectedGroupDirectRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
      odd h divisor V I cs out z:=by
  classical
  unfold actualOldLaterSelectedGroupBasisRead432 actualOldLaterSelectedPhysicalRoleOutputBasisRead432
  have he:(fun cs':List (Finset Mark×Finset Mark)=>
      ∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
        ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
          if actualOldLaterSelectedGroupMask432 W0 Lw allowed I cs I cs' j A C d then
            actualOutputCoefficient out (actualOldLaterPhysicalRoleAssignedVector432 D SLog mult
              (W z) (T z) roles odd I h cs' (Lw.word j z) A C (divisor z) (V z)
              (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
                (ho z) (hc z) d))
          else 0)=
      fun cs'=>if cs'=cs then actualOldLaterSelectedGroupDirectRead432 D SLog mult roles T W0 W agree
        ho hc Lw allowed odd h divisor V I cs' out z else 0:=by
    funext cs'
    by_cases h:cs'=cs <;> simp [actualOldLaterSelectedGroupMask432,h,actualOldLaterSelectedGroupDirectRead432]
  rw [he]
  exact actualOldListSumSingle432 _ (actualOldSubsetChainRoster_nodup432 roles.length) cs hcs _

theorem actualOldLaterGroupBasisBank_bound432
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
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(hcs:cs∈actualOldChronologicalInheritedChoiceRoster432 (Mark:=Mark) roles.length)
    (out:Finset Out)(z:Chart):
    ‖actualOldLaterSelectedGroupBasisRead432 D SLog mult roles T W0 W agree ho hc Lw allowed
      odd h divisor V I cs out z‖≤actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
      h p divPrice gPrice wo wp I cs out:=by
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
  rw [actualOldLaterSelectedGroupBasisRead_direct432 D SLog mult roles T W0 W agree ho hc Lw
    allowed odd h divisor V I cs hcs out z]
  unfold actualOldLaterSelectedGroupDirectRead432 actualOldLaterSelectedGroupBasisBank432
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
  by_cases ha:allowed I cs j A C d
  · simpa [ha] using hOne cs j A C d
  · simp only [ha,if_false,norm_zero]
    exact (norm_nonneg _).trans (hOne cs j A C d)

end
end Step17Source.Occupied.Marked
