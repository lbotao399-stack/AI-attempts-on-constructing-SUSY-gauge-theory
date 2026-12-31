import ActualOldLaterSelectedProvenanceConditionalRaw432
import ActualOldReverseHeldTaggedGammaMagnitudeScalarPrice432
import ActualOldLaterNextOutputBasisIntegratedEnvelope432

/-! Actual fixed held output packet magnitude tilt is only
a positive scalar COST. Keep literal same provenance localF
and one Used complex density; use exact scalar bound divided
by tilt, then restore tilt to norm. Never tilt numerical law. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851 XuGap.ActualRecordPathAssignments851
open XuGap.ActualPathMatrixWickRead851
open XuGap.Sprint19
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


theorem actualOldLaterProvenanceRawMagnitudePrice432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(Weight:(Used→ℝ)→ℂ)(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(out:Finset Out)(p R0 λ packet:ℝ)
    (hp:0≤p)
    (hPoint:∀z,‖actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W
      agree ho hc Lw allowed T pAllowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (V v))
      I cs out (chart z)‖≤p)
    (hInt:Integrable (fun z:Used→ℝ=>actualOldLaterSelectedProvenanceDirectRead432 D SLog mult roles W0 W
      agree ho hc Lw allowed T pAllowed odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (V v))
      I cs out (chart z)*Weight z*actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z))
    (hScalarInt:Integrable (fun z:Used→ℝ=>‖Weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z‖))
    (hR:Real.exp (λ*packet)*(∫z:Used→ℝ,‖Weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z‖)≤R0):
    Real.exp (λ*packet)*‖actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed w rows Sraw Zreads odd 1 y β divisor V chart Weight I cs out‖≤p*R0/h^out.card:=by
  let tilt:=Real.exp (λ*packet)
  have ht:0<tilt:=Real.exp_pos _
  have hR':(∫z:Used→ℝ,‖Weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z‖)≤R0/tilt:=by
    apply (le_div_iff₀ ht).mpr
    simpa [tilt,mul_comm] using hR
  have hb:=actualOldLaterProvenanceRawPrice432 D SLog mult roles W0 W agree ho hc Lw
    allowed T pAllowed w rows Sraw Zreads odd h y hh β divisor V chart Weight I cs out p (R0/tilt)
    hp hPoint hInt hScalarInt hR'
  calc
    _≤tilt*(p*(R0/tilt)/h^out.card):=mul_le_mul_of_nonneg_left hb ht.le
    _=p*R0/h^out.card:=by field_simp [ht.ne',ne_of_gt hh];ring

/-- A common held packet and same scalar bound once per actual
one-cs bank permit the literal next absolute radius weighted mass.
No global all-cs price is repeated. -/
theorem actualOldLaterProvenanceMagnitudeMass432
    (odd:Mark→Bool)(h y ρ:ℝ)(hh:0<h)(hρ:0≤ρ)(hρh:ρ≤h)
    (β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(Weight:(Used→ℝ)→ℂ)(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(p:Finset Out→ℝ)(R0 λ packet:ℝ)
    (hp:∀out,0≤p out)(hR0:0≤R0)
    (hB:∀out,Real.exp (λ*packet)*‖actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw
      allowed T pAllowed w rows Sraw Zreads odd 1 y β divisor V chart Weight I cs out‖≤p out*R0/h^out.card):
    Real.exp (λ*packet)*(∑out:Finset Out,ρ^out.card*
      ‖actualOldLaterProvenanceConditional432 D SLog mult roles W0 W agree ho hc Lw
        allowed T pAllowed w rows Sraw Zreads odd 1 y β divisor V chart Weight I cs out‖)≤
      (∑out:Finset Out,p out)*R0:=by
  classical
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro out _
  have hb:=mul_le_mul_of_nonneg_left (hB out) (pow_nonneg hρ _)
  have hr:ρ^out.card≤h^out.card:=pow_le_pow_left₀ hρ hρh _
  calc
    _≤ρ^out.card*(p out*R0/h^out.card):=by simpa [mul_assoc,mul_left_comm,mul_comm] using hb
    _≤h^out.card*(p out*R0/h^out.card):=mul_le_mul_of_nonneg_right hr (by positivity)
    _=p out*R0:=by field_simp [ne_of_gt hh]

end
end Step17Source.Occupied.Marked
