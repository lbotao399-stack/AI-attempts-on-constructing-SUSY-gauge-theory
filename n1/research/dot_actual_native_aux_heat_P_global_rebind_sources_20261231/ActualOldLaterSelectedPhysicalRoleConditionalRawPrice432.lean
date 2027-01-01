import ActualOldLaterSelectedPhysicalRoleOutputWeight432
import ActualOldLaterSelectedPhysicalRoleConditionalBank432

/-! Uniform physical carry: after the one actual selected
integration, divide the h-weighted output basis by h^degree
before storing a RAW next prior coefficient. The common
positive price is rescaled by exactly the same factor.
No reweighting of the physical Gaussian or scalar law. -/
namespace Step17Source.Occupied.Marked
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualCompletePathMatrix948 OriginalActualThreeListArgumentMatrices948
open Step17Source.Occupied.HardTwo
open Matrix MeasureTheory
open scoped BigOperators
noncomputable section
variable {N M:ℕ+}{G E K Optional Mark Chart I RR:Type}
  [Fintype G][DecidableEq G][Fintype E][DecidableEq E]
  [DecidableEq K][DecidableEq Optional]
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
variable [Fintype I][DecidableEq I][Fintype RR]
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
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
variable (allowed:ActualOldLaterSelectedAssignmentMask432 (Mark:=Mark) W0 Lw)
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads


theorem actualOldLaterSelectedPhysicalRoleConditionalBank_weight432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (J:Finset Mark)(out:Finset Out):
    actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc Lw allowed w A Sraw Zreads
      odd h y β divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v)) chart weight J out=
      (h:ℂ)^out.card*actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc Lw allowed w A Sraw Zreads
        odd 1 y β divisor Vg chart weight J out:=by
  unfold actualOldLaterSelectedPhysicalRoleConditionalBank432 actualOldNextUsedBasisIntegral432
  simp_rw [actualOldLaterSelectedPhysicalRoleOutputBasisRead_weight432 D SLog mult roles T W0 W agree ho hc Lw allowed
    odd h hh divisor Vg J out]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-- Exact physical next raw coefficient bound from the common
h-weighted output price p. This is the stage handoff, not
a second h multiplication of an already weighted prior. -/
theorem actualOldLaterSelectedPhysicalRoleRawConditionalPrice432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
    (Vg:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (J:Finset Mark)(out:Finset Out)(p:ℝ)
    (hPrice:‖actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc Lw allowed w A Sraw Zreads
      odd h y β divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (Vg v)) chart weight J out‖≤p):
    ‖actualOldLaterSelectedPhysicalRoleConditionalBank432 D SLog mult roles T W0 W agree ho hc Lw allowed w A Sraw Zreads
      odd 1 y β divisor Vg chart weight J out‖≤ p/h^out.card:=by
  rw [actualOldLaterSelectedPhysicalRoleConditionalBank_weight432 D SLog mult roles T W0 W agree ho hc Lw allowed w A Sraw Zreads
    odd h y hh β divisor Vg chart weight J out,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hh] at hPrice
  exact (le_div_iff₀ (pow_pos hh _)).mpr (by simpa [mul_comm] using hPrice)

end
end Step17Source.Occupied.Marked
