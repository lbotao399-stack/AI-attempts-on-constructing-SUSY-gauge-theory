import ActualOldInheritedChosenBasisProvenance432
import ActualOldLaterSelectedGroupPrice432
import ActualOldOccupiedGuardedPriorBasisPrice432
import ActualOldLaterSelectedPhysicalRoleOutputWeight432

/-! Keep each actual old canonical basis provenance before complete
physical open/send/accept eligibility and before Wick summation.
Same underlying three-list path assignment; its numerical scalar
is the signed chosen provenance instead of aggregated A. -/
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
    ActualOldLaterInheritedWickAssignment432 W0 A C→List (Basis×Basis)→Chart→Prior)
variable (pAllowed:Finset Mark→List (Finset Mark×Finset Mark)→
    ∀j:Fin Lw.count,∀A C:Basis,ActualOldLaterInheritedWickAssignment432 W0 A C→
      List (Basis×Basis)→Bool)

def actualOldLaterProvenanceAssignedScalar432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (bs:List (Basis×Basis))(z:Chart):ℂ:=
  (h:ℂ)^(A.card+C.card)*
    actualOldInheritedChosenProvenance432 odd
      (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs z))) I cs A bs*
    actualOutputCoefficient C ((Lw.word j z).term.1 •
      actualComparisonCanonicalSymbol (Lw.word j z).term.2)*divisor z

def actualOldLaterProvenanceAssignedRead432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)
    (bs:List (Basis×Basis))(z:Chart):ℂ:=
  actualOutputCoefficient out
    (actualOldLaterProvenanceAssignedScalar432 D SLog mult roles W0 Lw T odd h divisor I cs j A C d bs z •
      (V z*actualPathAssignmentVector (actualOldLaterInheritedThreeListKey432 A C)
        (actualOldResolvedOpen432 N M (W z)).bank (actualOldResolvedPair432 N M (W z)).bank h
        (actualPhysicalAssignmentTransport432 (actualOldLaterInheritedThreeListKey432 A C)
          (ho z) (hc z) d)))

def actualOldLaterSelectedProvenanceDirectRead432
    (odd:Mark→Bool)(h:ℝ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart):ℂ:=
  ∑j:Fin Lw.count,∑A:Basis,∑C:Basis,
    ∑d:ActualOldLaterInheritedWickAssignment432 W0 A C,
      ((actualOldInheritedProvenanceRoster432 (N:=N) roles.length).map (fun bs=>
        if allowed I cs j A C d && pAllowed I cs j A C d bs then
          actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw T
            odd h divisor V I cs out j A C d bs z else 0)).sum

/-- Positive price splits by all original numbered provenance
before summing. Original comparison/graph/row envelopes remain common. -/
theorem actualOldLaterProvenanceAssignedRead_bound432
    (odd:Mark→Bool)(h:ℝ)(hh:0<h)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=roles.length)
    (hPrior:∀j A C d bs z,∀i:Fin roles.length,∀J B,
      ‖actualOutputCoefficient B (actualOldLaterPhysicalRoleEntry432 D SLog mult
        (T j A C d bs z) (roles.get i) J)‖≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ J B)
    (divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z B,‖actualOutputCoefficient B (V z)‖≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart)
    (j:Fin Lw.count)(A C:Basis)(d:ActualOldLaterInheritedWickAssignment432 W0 A C)(bs:List (Basis×Basis)):
    ‖actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw T
      odd h divisor V I cs out j A C d bs z‖≤
      actualOldLaterNextBasisEnvelope432 W0 A C h
        (actualOldInheritedChosenProvenancePrice432 p I cs A bs)
        (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
        divPrice gPrice wo wp d out:=by
  classical
  let key:=actualOldLaterInheritedThreeListKey432 A C
  let scalar:=actualOldLaterProvenanceAssignedScalar432 D SLog mult roles W0 Lw T odd h divisor I cs j A C d bs
  have hscalar:∀z,‖scalar z‖≤h^(A.card+C.card)*
      actualOldInheritedChosenProvenancePrice432 p I cs A bs*
      (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)*divPrice:=by
    intro q
    have hp0:=actualOldInheritedChosenProvenancePrice_bound432 odd
      (roles.map (actualOldLaterPhysicalRoleEntry432 D SLog mult (T j A C d bs q))) p
      (by simpa using hlen) (fun i J B=>by
        simpa only [List.get_map] using hPrior j A C d bs q ⟨i.val,by simpa using i.isLt⟩ J B)
      I cs A bs
    have hw:‖actualOutputCoefficient C ((Lw.word j q).term.1 •
      actualComparisonCanonicalSymbol (Lw.word j q).term.2)‖≤
      Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖:=by
      simp only [map_smul,smul_eq_mul,norm_mul,Lw.rawEq]
      exact mul_le_mul_of_nonneg_right (Lw.priceBound j q) (norm_nonneg _)
    simp only [scalar,actualOldLaterProvenanceAssignedScalar432,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]
    gcongr <;> first | exact hp0 | exact hw | apply hDiv
  unfold actualOldLaterProvenanceAssignedRead432
  rw [←actualOldPulledVector_eq_transported432 key (ho z) (hc z) d h]
  exact actualChartPostWickPerBasisEnvelope_bound432
    (fun z=>actualPhysicalOpenPullCoeff432 key (ho z))
    (fun z=>actualPhysicalPairPullCoeff432 key (hc z))
    (fun _ p=>p.1)
    (fun i p=>wo (key i) p.1 p.2) (fun i j p=>wp (key i) (key j) p) h
    scalar V _ gPrice (fun z i p=>hoo z (key i) p.1 p.2)
    (fun z i j p=>hcp z (key i) (key j) p) hscalar hG z d out

/-- Provenance mass is not duplicated: its price sums to the
former envelope exactly because that envelope is linear in
the one OLD basis price. -/
theorem actualOldLaterProvenanceEnvelope_sum432
    (p:List (Finset Mark→Basis→ℝ))(h:ℝ)(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(A C:Basis)
    (compPrice divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (d:ActualOldLaterInheritedWickAssignment432 W0 A C)(out:Finset Out):
    ((actualOldInheritedProvenanceRoster432 (N:=N) p.length).map (fun bs=>
      actualOldLaterNextBasisEnvelope432 W0 A C h
        (actualOldInheritedChosenProvenancePrice432 p I cs A bs)
        compPrice divPrice gPrice wo wp d out)).sum=
    actualOldLaterNextBasisEnvelope432 W0 A C h
      (actualOldInheritedChosenBasisPrice432 p I cs A) compPrice divPrice gPrice wo wp d out:=by
  unfold actualOldLaterNextBasisEnvelope432 actualChartPostWickPerBasisEnvelope432
  simp_rw [List.sum_map_mul_right,List.sum_map_mul_left,actualOldInheritedChosenProvenancePriceSum432]

theorem actualOldLaterSelectedProvenanceDirectRead_bound432
    (odd:Mark→Bool)(h:ℝ)(hh:0<h)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=roles.length)
    (hPrior:∀j A C d bs z,∀i:Fin roles.length,∀J B,
      ‖actualOutputCoefficient B (actualOldLaterPhysicalRoleEntry432 D SLog mult
        (T j A C d bs z) (roles.get i) J)‖≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ J B)
    (divPrice:ℝ)(gPrice:Finset Out→ℝ)
    (hDiv:∀z,‖divisor z‖≤divPrice)(hG:∀z B,‖actualOutputCoefficient B (V z)‖≤gPrice B)
    (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
    (hoo:∀z i j p,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j p)‖≤wo i j p)
    (hcp:∀z i j p,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j p)‖≤wp i j p)
    (I:Finset Mark)(cs:List (Finset Mark×Finset Mark))(out:Finset Out)(z:Chart):
    ‖actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed odd h divisor V I cs out z‖≤
      actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw h p
        divPrice gPrice wo wp I cs out:=by
  classical
  unfold actualOldLaterSelectedProvenanceDirectRead432 actualOldLaterSelectedGroupBasisBank432
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum;intro j _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum;intro A _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum;intro C _
  refine (norm_sum_le _ _).trans ?_
  apply Finset.sum_le_sum;intro d _
  rw [←actualOldLaterProvenanceEnvelope_sum432 W0 p h I cs A C
    (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
    divPrice gPrice wo wp d out,hlen]
  refine (norm_list_sum_le _).trans ?_
  simp only [List.map_map,Function.comp_apply]
  apply List.sum_le_sum
  intro bs hbs
  have hOne:=actualOldLaterProvenanceAssignedRead_bound432 D SLog mult roles W0 W agree ho hc
    Lw T odd h hh divisor V p hlen hPrior divPrice gPrice hDiv hG wo wp hoo hcp I cs out z j A C d bs
  by_cases he:allowed I cs j A C d && pAllowed I cs j A C d bs
  · simpa [he] using hOne
  · simpa [he] using (norm_nonneg _).trans hOne


end
end Step17Source.Occupied.Marked
