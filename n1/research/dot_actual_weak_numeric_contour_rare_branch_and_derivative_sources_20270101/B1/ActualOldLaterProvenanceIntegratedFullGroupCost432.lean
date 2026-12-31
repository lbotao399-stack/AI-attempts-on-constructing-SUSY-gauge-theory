import ActualOldLaterProvenanceMagnitudeRawPrice432
import ActualOldLaterSelectedGroupBasisWeightedMass432

/-! Direct original one-cs provenance integrated full cost,
with true d,bs-specific guarded inherited Prior and pAllowed.
The pointwise bank is derived from existing chosen provenance
positive partition, hInt from actual measurable full read
and same scalar density. No per-output scalar refit or all-cs
mass repeated. The genuine same Γ scalar tilt receipt can
be the actual physical local magnitude terminal. Source-only. -/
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

theorem actualOldLaterProvenanceIntegratedGroupPoint432(out:Finset Out)(z:Used→ℝ):
    ‖F out z‖≤GP out:=
  actualOldLaterSelectedProvenanceDirectRead_bound432 D SLog mult roles W0 W agree ho hc
    Lw allowed T pAllowed odd h hh divisor Vh p hlen hPrior divPrice gPrice hDiv hG wo wp hoo hcp
    I0 cs0 out (chart z)

theorem actualOldLaterProvenanceIntegratedGroupCost432
    (R0 λ packet:ℝ)
    (hScalarInt:Integrable SD)
    (hR:Real.exp (λ*packet)*(∫z:Used→ℝ,SD z)≤R0)
    (hMeas:∀out,AEStronglyMeasurable
      (fun z:Used→ℝ=>F out z*Weight z*ρU z) volume):
    ∀out,Real.exp (λ*packet)*‖Raw out‖≤GP out*R0/h^out.card:=by
  intro out
  have hp0:0≤GP out:=(norm_nonneg _).trans
    (actualOldLaterProvenanceIntegratedGroupPoint432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed w rows Sraw Zreads odd h hh divisor V chart I0 cs0 p hlen divPrice gPrice
      wo wp hPrior hDiv hG hoo hcp out 0)
  have hPt:∀z,‖F out z‖≤GP out:=
    actualOldLaterProvenanceIntegratedGroupPoint432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed w rows Sraw Zreads odd h hh divisor V chart I0 cs0 p hlen divPrice gPrice
      wo wp hPrior hDiv hG hoo hcp out
  have hInt:Integrable (fun z:Used→ℝ=>F out z*Weight z*ρU z):=by
    apply (hScalarInt.const_mul (GP out)).mono' (hMeas out)
    apply Filter.Eventually.of_forall
    intro z
    simp only [norm_mul,SD,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hPt z) (norm_nonneg _)) (norm_nonneg _)
  exact actualOldLaterProvenanceRawMagnitudePrice432 D SLog mult roles W0 W agree ho hc Lw
    allowed T pAllowed w rows Sraw Zreads odd h y hh β divisor V chart Weight I0 cs0 out
    (GP out) R0 λ packet hp0 hPt hInt hScalarInt hR

theorem actualOldLaterProvenanceIntegratedFullGroupCost432
    (s b ρ ρnext R0 λ packet:ℝ)(hb:0<b)(hs:0≤s)(hρ:0<ρ)
    (hAbs:h*s+2*Real.sqrt b≤ρ)(hnext:0≤ρnext)(hCarry:ρnext≤h)
    (hPos:∀F∈p,∀J B,0≤F J B)(hD:0≤divPrice)(hGP:∀B,0≤gPrice B)
    (hwo:∀i j q,0≤wo i j q)(hwp:∀i j q,0≤wp i j q)
    (hopen:∀i,∑j:Out,∑q,wo i j q≤s)(hpair:∀i,∑j:K0,∑q,wp i j q≤b)
    (z0:Chart)(hR0:0≤R0)
    (hScalarInt:Integrable SD)
    (hR:Real.exp (λ*packet)*(∫z:Used→ℝ,SD z)≤R0)
    (hMeas:∀out,AEStronglyMeasurable
      (fun z:Used→ℝ=>F out z*Weight z*ρU z) volume):
    Real.exp (λ*packet)*(∑out:Finset Out,ρnext^out.card*‖Raw out‖)≤
      (divPrice*(∑B:Finset Out,gPrice B)*
        actualOldPositivePartitionChoice432
          (p.map (fun F J=>∑A:Basis,ρ^A.card*F J A)) I0 cs0*
        (∑j:Fin Lw.count,Lw.price j*(ρ+1/(2*ρ))^(Lw.raw j).length))*R0:=by
  have hB:=actualOldLaterProvenanceIntegratedGroupCost432 D SLog mult roles W0 W agree ho hc Lw
    allowed T pAllowed w rows Sraw Zreads odd h y hh β divisor V chart Weight I0 cs0 p hlen
    divPrice gPrice wo wp hPrior hDiv hG hoo hcp R0 λ packet hScalarInt hR hMeas
  have hP:∀out,0≤GP out:=fun out=>(norm_nonneg _).trans
    (actualOldLaterProvenanceIntegratedGroupPoint432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed w rows Sraw Zreads odd h hh divisor V chart I0 cs0 p hlen divPrice gPrice
      wo wp hPrior hDiv hG hoo hcp out 0)
  have hM:=actualOldLaterProvenanceMagnitudeMass432 D SLog mult roles W0 W agree ho hc Lw
    allowed T pAllowed w rows Sraw Zreads odd h y ρnext hh hnext hCarry β divisor V
      chart Weight I0 cs0 GP R0 λ packet hP hR0 hB
  exact hM.trans (mul_le_mul_of_nonneg_right
    (actualOldLaterSelectedGroupBasisBankWeightedMass_bound432 D SLog mult roles W0 Lw
      h s b ρ hh hb hs hρ hAbs p hPos divPrice hD gPrice hGP wo wp hwo hwp hopen hpair z0 I0 cs0) hR0)

end
end Step17Source.Occupied.Marked
