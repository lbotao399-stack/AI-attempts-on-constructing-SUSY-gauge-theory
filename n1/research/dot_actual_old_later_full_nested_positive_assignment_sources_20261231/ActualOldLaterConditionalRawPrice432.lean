import ActualOldLaterNextOutputBasisWeight432
import ActualOldLaterNextConditionalBank432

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
variable {N M:ℕ+}{E S K Mark Chart I RR:Type}{mult:E→ℕ}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable [LinearOrder (Slot N.val)][LinearOrder (SignedSlot (Slot N.val))]
variable [LinearOrder (SignedSlot (Slot M.val))][Fintype Mark][LinearOrder Mark]
variable [Fintype I][DecidableEq I][Fintype RR]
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
variable (Lw:ActualOldCommonChartDuhamelWords432 (N:=N)(M:=M)(Chart:=Chart))
local notation "OP" => (actualOldResolvedOpen432 N M W0).bank
local notation "CP" => (actualOldResolvedPair432 N M W0).bank
local notation "K0" => ActualSlots (Slot N.val)
local notation "Out" => SignedSlot (Slot M.val)
local notation "Basis" => Finset (SignedSlot (Slot N.val))
variable (w:Windows I (Link N.val×Fin 3))(A:Rows (Link N.val×Fin 3) RR)
variable (Sraw:Finset (Link N.val))(Zreads:Finset I)
local notation "Used" => actualOldComponentCoordinates432 w Sraw Zreads


theorem actualOldLaterNextConditionalBank_weight432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
    (G:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (J:Finset Mark)(out:Finset Out):
    actualOldLaterNextConditionalBank432 D R P O T W0 W agree ho hc Lw w A Sraw Zreads
      odd h y β divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (G v)) chart weight J out=
      (h:ℂ)^out.card*actualOldLaterNextConditionalBank432 D R P O T W0 W agree ho hc Lw w A Sraw Zreads
        odd 1 y β divisor G chart weight J out:=by
  unfold actualOldLaterNextConditionalBank432 actualOldNextUsedBasisIntegral432
  simp_rw [actualOldLaterNextOutputBasisRead_weight432 D R P O T W0 W agree ho hc Lw
    odd h hh divisor G J out]
  simp_rw [mul_assoc]
  rw [integral_const_mul]

/-- Exact physical next raw coefficient bound from the common
h-weighted output price p. This is the stage handoff, not
a second h multiplication of an already weighted prior. -/
theorem actualOldLaterNextRawConditionalPrice432
    (odd:Mark→Bool)(h y:ℝ)(hh:0<h)(β:ℂ)(divisor:Chart→ℂ)
    (G:Chart→OldInheritedExt432 M.val)
    (chart:(Used→ℝ)→Chart)(weight:(Used→ℝ)→ℂ)
    (J:Finset Mark)(out:Finset Out)(p:ℝ)
    (hPrice:‖actualOldLaterNextConditionalBank432 D R P O T W0 W agree ho hc Lw w A Sraw Zreads
      odd h y β divisor (fun v=>actualExteriorLetterWeightMap (h:ℂ) (G v)) chart weight J out‖≤p):
    ‖actualOldLaterNextConditionalBank432 D R P O T W0 W agree ho hc Lw w A Sraw Zreads
      odd 1 y β divisor G chart weight J out‖≤ p/h^out.card:=by
  rw [actualOldLaterNextConditionalBank_weight432 D R P O T W0 W agree ho hc Lw w A Sraw Zreads
    odd h y hh β divisor G chart weight J out,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hh] at hPrice
  exact (le_div_iff₀ (pow_pos hh _)).mpr (by simpa [mul_comm] using hPrice)

/-- Next physical input radius ρ shares previous actual
output normalization h_old: use the ratio ρ/h_old on its
stored WEIGHTED positive bank, not ρ itself. -/
theorem actualOldNextBankRawRadius_eq432
    (hOld ρ:ℝ)(hh:0<hOld)(p:Finset Out→ℝ):
    (∑out:Finset Out,ρ^out.card*(p out/hOld^out.card))=
      ∑out:Finset Out,(ρ/hOld)^out.card*p out:=by
  apply Finset.sum_congr rfl
  intro out _
  rw [div_pow]
  ring

end
end Step17Source.Occupied.Marked
