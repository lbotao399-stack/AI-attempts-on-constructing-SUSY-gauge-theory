import ActualOldLaterProvenanceIntegratedFullGroupCost432
import ActualOldLaterProvenanceMagnitudeRawPrice432
import ActualOldLaterSelectedGroupBasisWeightedMass432

/-! Literal original selected provenance term BEFORE positive
sum. A branch-specific rare event restricts the same scalar
density in that branch only, while original χrare amplitude
remains already inside its exact prior coefficient. No
duplicate profile or common scalar event silently replacing
different selected old E companion events. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open XuGap.Sprint19 Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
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


variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link N.val×Fin 3))(rows:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used"=>actualOldComponentCoordinates432 w Sraw Zreads


variable (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)
variable (divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
variable (chart:(Used→ℝ)→Chart)(Weight:(Used→ℝ)→ℂ)
variable (I0:Finset Mark)(cs0:List (Finset Mark×Finset Mark))
variable (p:List (Finset Mark→Basis→ℝ))(hlen:p.length=roles.length)
variable (divPrice:ℝ)(gPrice:Finset Out→ℝ)
variable (wo:∀i:K0,∀j:Out,OP.Path i j→ℝ)(wp:∀i j:K0,CP.Path i j→ℝ)
local notation "Vh"=>fun v=>actualExteriorLetterWeightMap (h:ℂ) (V v)
local notation "GP"=>actualOldLaterSelectedGroupBasisBank432 D SLog mult roles W0 Lw
  h p divPrice gPrice wo wp I0 cs0
local notation "F" out z=>actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W
  agree ho hc Lw allowed T pAllowed odd h divisor Vh I0 cs0 out (chart z)
local notation "ρU" z=>actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z
local notation "Raw" out=>actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw
  allowed T pAllowed w rows Sraw Zreads odd 1 y β divisor V chart Weight I0 cs0 out
local notation "SD"=>fun z:Used→ℝ=>‖Weight z‖*‖ρU z‖
variable (hPrior:∀j A C d bs z,∀i:Fin roles.length,∀J B,
      ‖actualOutputCoefficient B (actualOldLaterPhysicalRoleEntry432 D SLog mult
        (T j A C d bs z) (roles.get i) J)‖≤p.get ⟨i.val,hlen.symm ▸ i.isLt⟩ J B)
variable (hDiv:∀z,‖divisor z‖≤divPrice)
variable (hG:∀z B,‖actualOutputCoefficient B (Vh z)‖≤gPrice B)
variable (hoo:∀z i j q,‖(actualOldResolvedOpen432 N M (W z)).bank.coef i j ((ho z).shape i j q)‖≤wo i j q)
variable (hcp:∀z i j q,‖(actualOldResolvedPair432 N M (W z)).bank.coef i j ((hc z).shape i j q)‖≤wp i j q)


/-- Number every original provenance list occurrence before
taking any absolute value, including numerically zero terms
and repeated underlying labels. The original list position
is retained, not replaced by its image Finset. -/
local notation "Roster"=>actualOldInheritedProvenanceRoster432 (N:=N) roles.length
abbrev ActualOldProvenanceBranchIndex432:Type:=
  Σj:Fin Lw.count,ΣA:Basis,ΣC:Basis,Σd:ActualOldLaterInheritedWickAssignment432 W0 A C,
    Fin Roster.length
local notation "Branch"=>ActualOldProvenanceBranchIndex432 roles W0 Lw
local instance : Fintype Branch:=inferInstance

def actualOldProvenanceBranchTerm432(out:Finset Out)(b:Branch)(z:Used→ℝ):ℂ:=
  let j:=b.1
  let A:=b.2.1
  let C:=b.2.2.1
  let d:=b.2.2.2.1
  let bs:=Roster.get b.2.2.2.2
  if allowed I0 cs0 j A C d && pAllowed I0 cs0 j A C d bs then
    actualOldLaterProvenanceAssignedRead432 D SLog mult roles W0 W agree ho hc Lw T
      odd h divisor Vh I0 cs0 out j A C d bs (chart z)
  else 0

def actualOldProvenanceBranchPrice432(out:Finset Out)(b:Branch):ℝ:=
  let j:=b.1
  let A:=b.2.1
  let C:=b.2.2.1
  let d:=b.2.2.2.1
  let bs:=Roster.get b.2.2.2.2
  actualOldLaterNextBasisEnvelope432 W0 A C h
    (actualOldInheritedChosenProvenancePrice432 p I0 cs0 A bs)
    (Lw.price j*‖actualOutputCoefficient C (actualComparisonCanonicalSymbol (Lw.raw j))‖)
    divPrice gPrice wo wp d out

local notation "Term"=>actualOldProvenanceBranchTerm432 D SLog mult roles W0 W agree ho hc
  Lw allowed T pAllowed w rows Sraw Zreads odd h divisor V chart I0 cs0
local notation "BP"=>actualOldProvenanceBranchPrice432 roles W0 Lw h p divPrice gPrice wo wp I0 cs0

theorem actualOldProvenanceBranchSum432(out:Finset Out)(z:Used→ℝ):
    F out z=∑b:Branch,Term out b z:=by
  classical
  unfold actualOldLaterSelectedProvenanceDirectRead432
  simp only [ActualOldProvenanceBranchIndex432,actualOldProvenanceBranchTerm432,Fintype.sum_sigma]
  simp_rw [List.sum_map_eq_sum_get]

theorem actualOldProvenanceBranchPointPrice432(out:Finset Out)(b:Branch)(z:Used→ℝ):
    ‖Term out b z‖≤BP out b:=by
  rcases b with ⟨j,A,C,d,b⟩
  have hOne:=actualOldLaterProvenanceAssignedRead_bound432 D SLog mult roles W0 W agree ho hc
    Lw T odd h hh divisor Vh p hlen hPrior divPrice gPrice hDiv hG wo wp hoo hcp
    I0 cs0 out (chart z) j A C d (Roster.get b)
  unfold actualOldProvenanceBranchTerm432 actualOldProvenanceBranchPrice432
  split
  · exact hOne
  · exact (norm_nonneg _).trans hOne

/-- Actual distinct selected prior E companion representatives
may vary with the full j,A,C,d,bs provenance. Their original
χrare amplitude is ALREADY inside Term. Use only the event
of its actual chosen large argument to restrict the scalar
absolute density in each branch. No second χrare amplitude,
no product of another probability, and no rare event
applied to other branch coefficients. -/
variable (live:Branch→(Used→ℝ)→Prop)
variable [∀b,DecidablePred (live b)]
variable (hLive:∀out b z,¬live b z→Term out b z=0)
variable (R:Branch→ℝ)(hRpos:∀b,0≤R b)
local notation "SDb" b z=>if live b z then SD z else 0
variable (hScalarInt:∀b,Integrable (SDb b))
variable (hR:∀b,(∫z:Used→ℝ,SDb b z)≤R b)
variable (hMeas:∀out b,AEStronglyMeasurable
  (fun z:Used→ℝ=>Term out b z*Weight z*ρU z) volume)

theorem actualOldProvenanceBranchIntegrable432(out:Finset Out)(b:Branch):
    Integrable (fun z:Used→ℝ=>Term out b z*Weight z*ρU z):=by
  have hP:0≤BP out b:=(norm_nonneg _).trans
    (actualOldProvenanceBranchPointPrice432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
      w rows Sraw Zreads odd h hh divisor V chart I0 cs0 p hlen divPrice gPrice wo wp
      hPrior hDiv hG hoo hcp out b 0)
  refine ((hScalarInt b).const_mul (BP out b)).mono' (hMeas out b) ?_
  filter_upwards [] with z
  by_cases hz:live b z
  · have hp:=actualOldProvenanceBranchPointPrice432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
      w rows Sraw Zreads odd h hh divisor V chart I0 cs0 p hlen divPrice gPrice wo wp
      hPrior hDiv hG hoo hcp out b z
    simp only [norm_mul,SDb,hz,if_true,SD,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
  · simp [hLive out b z hz,hz]

theorem actualOldProvenanceBranchIntegratedPrice432(out:Finset Out)(b:Branch):
    ‖∫z:Used→ℝ,Term out b z*Weight z*ρU z‖≤BP out b*R b:=by
  have hP:0≤BP out b:=(norm_nonneg _).trans
    (actualOldProvenanceBranchPointPrice432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
      w rows Sraw Zreads odd h hh divisor V chart I0 cs0 p hlen divPrice gPrice wo wp
      hPrior hDiv hG hoo hcp out b 0)
  calc
    _≤∫z:Used→ℝ,‖Term out b z*Weight z*ρU z‖:=norm_integral_le_integral_norm _
    _≤∫z:Used→ℝ,BP out b*SDb b z:=by
      apply integral_mono (actualOldProvenanceBranchIntegrable432 D SLog mult roles W0 W agree ho hc
        Lw allowed T pAllowed w rows Sraw Zreads odd h y hh β divisor V chart Weight I0 cs0 p hlen
        divPrice gPrice wo wp hPrior hDiv hG hoo hcp live hLive hScalarInt hMeas out b).norm
        ((hScalarInt b).const_mul (BP out b))
      intro z
      by_cases hz:live b z
      · have hp:=actualOldProvenanceBranchPointPrice432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
          w rows Sraw Zreads odd h hh divisor V chart I0 cs0 p hlen divPrice gPrice wo wp
          hPrior hDiv hG hoo hcp out b z
        simp only [norm_mul,SDb,hz,if_true,SD,←mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp (norm_nonneg _)) (norm_nonneg _)
      · simp [hLive out b z hz,hz]
    _≤_:=by rw [integral_const_mul];exact mul_le_mul_of_nonneg_left (hR b) hP

/-- Exact same numerical Raw as before; weighted positive
sum over actual branch occurrences with its own scalar
cost. A common R0 is a valid simplification only if it
bounds EACH actual branch price, and only before the
subsequent positive combinatorics. -/
theorem actualOldProvenanceBranchIntegratedRawPrice432(out:Finset Out):
    h^out.card*‖Raw out‖≤∑b:Branch,BP out b*R b:=by
  have hEq:actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
       w rows Sraw Zreads odd h y β divisor Vh chart Weight I0 cs0 out=
       (h:ℂ)^out.card*Raw out:=
    actualOldLaterProvenanceConditional_weight432 D SLog mult roles W0 W agree ho hc Lw allowed T pAllowed
      w rows Sraw Zreads odd h y hh β divisor V chart Weight I0 cs0 out
  rw [←show ‖(h:ℂ)^out.card*Raw out‖=h^out.card*‖Raw out‖ from by
    simp [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh]]
  rw [←hEq]
  unfold actualOldLaterProvenanceConditional432 actualOldNextUsedBasisIntegral432
  simp_rw [actualOldProvenanceBranchSum432 D SLog mult roles W0 W agree ho hc Lw allowed
    T pAllowed w rows Sraw Zreads odd h divisor V chart I0 cs0 out,Finset.sum_mul]
  rw [integral_finset_sum]
  · refine (norm_sum_le _ _).trans ?_
    exact Finset.sum_le_sum fun b _=>actualOldProvenanceBranchIntegratedPrice432 D SLog mult roles
      W0 W agree ho hc Lw allowed T pAllowed w rows Sraw Zreads odd h y hh β divisor V chart
      Weight I0 cs0 p hlen divPrice gPrice wo wp hPrior hDiv hG hoo hcp live hLive R
      hScalarInt hR hMeas out b
  · intro b _
    exact actualOldProvenanceBranchIntegrable432 D SLog mult roles W0 W agree ho hc Lw allowed
      T pAllowed w rows Sraw Zreads odd h y hh β divisor V chart Weight I0 cs0 p hlen divPrice
      gPrice wo wp hPrior hDiv hG hoo hcp live hLive hScalarInt hMeas out b

end
end Step17Source.Occupied.Marked
