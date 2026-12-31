import ActualOldLaterAssignmentGuardedDirectRead432
import ActualOldLaterNextOutputBasisIntegratedEnvelope432

/-! Same original one Used Gaussian with assignment-specific
guarded prior E/K. A common scalar Weight, including true
shared rare-event price, is permitted only when it is the
actual literal common scalar on every allowed assignment.
Any varying current role multiplier remains INSIDE T_jACd
or its actual assignment coefficient. One raw letter-weight
normalization after the one integral. Source only. -/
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
    ActualOldLaterInheritedWickAssignment432 W0 A C→Chart→Prior)


variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link N.val×Fin 3))(rows:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used"=>actualOldComponentCoordinates432 w Sraw Zreads

def actualOldLaterAssignmentGuardedConditional432
    (odd:Mark→Bool)(h y:ℝ)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(Weight:(Used→ℝ)→ℂ)(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(out:Finset Out):ℂ:=
  actualOldNextUsedBasisIntegral432 w rows Used y β Weight
    (fun z=>actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles W0 W
      agree ho hc Lw allowed T odd h divisor V I cs out (chart z))

theorem actualOldLaterAssignmentGuardedConditional_weight432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(Weight:(Used→ℝ)→ℂ)(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(out:Finset Out):
    actualOldLaterAssignmentGuardedConditional432 D SLog mult roles W0 W agree ho hc Lw allowed T
      w rows Sraw Zreads odd h y β divisor (fun z=>actualExteriorLetterWeightMap (h:ℂ) (V z))
      chart Weight I cs out=
      (h:ℂ)^out.card*actualOldLaterAssignmentGuardedConditional432 D SLog mult roles W0 W
        agree ho hc Lw allowed T w rows Sraw Zreads odd 1 y β divisor V chart Weight I cs out:=by
  unfold actualOldLaterAssignmentGuardedConditional432 actualOldNextUsedBasisIntegral432
  simp_rw [actualOldLaterAssignmentGuardedDirectRead_weight432 D SLog mult roles W0 W
    agree ho hc Lw allowed T odd h hh divisor V I cs out]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-- Direct one-law physical raw price. Same per-cs pointwise
common positive bank is already derived by the exact
assignment-dependent guard bound; hR is true common scalar
price from the original incident source, not inferred from it. -/
theorem actualOldLaterAssignmentGuardedRawPrice432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)(V:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(Weight:(Used→ℝ)→ℂ)(I:Finset Mark)
    (cs:List (Finset Mark×Finset Mark))(out:Finset Out)(p R0:ℝ)
    (hp:0≤p)
    (hPoint:∀z,‖actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles W0 W
      agree ho hc Lw allowed T odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (V v))
      I cs out (chart z)‖≤p)
    (hInt:Integrable (fun z:Used→ℝ=>actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles W0 W
      agree ho hc Lw allowed T odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (V v))
      I cs out (chart z)*Weight z*actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z))
    (hScalarInt:Integrable (fun z:Used→ℝ=>‖Weight z‖*
      ‖actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z‖))
    (hR:(∫z:Used→ℝ,‖Weight z‖*‖actualComplexDensity (actualHeldLocalPrecision w rows Used y) β z‖)≤R0):
    ‖actualOldLaterAssignmentGuardedConditional432 D SLog mult roles W0 W agree ho hc Lw allowed T
      w rows Sraw Zreads odd 1 y β divisor V chart Weight I cs out‖≤p*R0/h^out.card:=by
  have hb:=actualOldNextUsedBasisIntegral_bound432 w rows Used y β Weight
    (fun z=>actualOldLaterSelectedAssignmentGuardedDirectRead432 D SLog mult roles W0 W
      agree ho hc Lw allowed T odd h divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (V v))
      I cs out (chart z)) p R0 hp hPoint hInt hScalarInt hR
  change ‖actualOldLaterAssignmentGuardedConditional432 D SLog mult roles W0 W agree ho hc Lw allowed T
    w rows Sraw Zreads odd h y β divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (V v))
    chart Weight I cs out‖≤_ at hb
  rw [actualOldLaterAssignmentGuardedConditional_weight432 D SLog mult roles W0 W agree ho hc Lw
    allowed T w rows Sraw Zreads odd h y hh β divisor V chart Weight I cs out,
    norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hh] at hb
  apply (le_div_iff₀ (pow_pos hh _)).mpr
  simpa [mul_comm] using hb

end
end Step17Source.Occupied.Marked