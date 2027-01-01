import ActualOldNativeRawComparisonThreshold432
import ActualOldNativeUnaffectedComparisonMacroMargin432

/-! Fixed L,J,K: a single strict macro smallness of (D+1)*tlarge
pays the original fine comparison and final raw-Q analytic tests,
plus any independently supplied positive native H/local threshold.
The original scale relation r*tlarge→0 is the physical input;
this theorem does not assume a uniform in L bound. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo

theorem actualOldNativeFinalCapDominatesFine432 (step:ActualOrdinaryHistoryStep)(D K:ℕ)(A:ℝ)(hA:0≤A):
    0≤actualOldNativeRawFineComparisonChordCap432 step K A ∧
    actualOldNativeRawFineComparisonChordCap432 step K A≤actualOldNativeOriginalWeakComparisonFinalCap432 step D K A:=by
  have hd:0≤actualOldNativeRawFineComparisonChordCap432 step K A:=by unfold actualOldNativeRawFineComparisonChordCap432;positivity
  refine ⟨hd,?_⟩
  unfold actualOldNativeOriginalWeakComparisonFinalCap432 actualOldNativeOriginalWeakComparisonDelta432
    actualOldNativeOriginalWeakComparisonQCap432
  have h0:0≤50*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A:=by positivity
  have h1:0≤24*(50*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A+A)*(2*(D:ℝ)+2):=by positivity
  have h2:0≤8*(step.L:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A:=by positivity
  linarith

theorem actualOldNativeFinalMacroThreshold432(step:ActualOrdinaryHistoryStep)(K:ℕ)
    (δF δQ δlocal:ℝ)(hF:0<δF)(hQ:0<δQ)(hLoc:0<δlocal):
    ∃ε:ℝ,0<ε ∧ ∀D:ℕ,∀A:ℝ,0≤A→((D:ℝ)+1)*A<ε→
      let d:=actualOldNativeRawFineComparisonChordCap432 step K A
      let δ:=actualOldNativeOriginalWeakComparisonFinalCap432 step D K A
      0≤δ ∧ 3*(K:ℝ)*d<1 ∧ 3*(K:ℝ)*d<δF ∧
      25*(K:ℝ)*δ<1 ∧ 3*(K:ℝ)*δ<δF ∧
      (25*(K:ℝ)*δ)^2/2<δQ ∧ δ<δlocal ∧ 3*(K:ℝ)*δ<δlocal:=by
  obtain ⟨C,hC,hc⟩:=actualOldNativeOriginalWeakComparisonLinearRadius432 step K
  let τ:=min (min 1 δF) (min δQ δlocal)
  have hτ:0<τ:=lt_min (lt_min (by norm_num) hF) (lt_min hQ hLoc)
  have hτ1:τ≤1:=(min_le_left _ _).trans (min_le_left _ _)
  have hτF:τ≤δF:=(min_le_left _ _).trans (min_le_right _ _)
  have hτQ:τ≤δQ:=(min_le_right _ _).trans (min_le_left _ _)
  have hτL:τ≤δlocal:=(min_le_right _ _).trans (min_le_right _ _)
  let B:=1+25*(K:ℝ)*C+C
  have hB:0<B:=by dsimp [B];positivity
  refine ⟨τ/B,div_pos hτ hB,?_⟩
  intro D A hA hSmall d δ
  have hDA:0≤((D:ℝ)+1)*A:=by positivity
  have hBudget:B*(((D:ℝ)+1)*A)<τ:=by
    have hh:(((D:ℝ)+1)*A)*B<τ:=(lt_div_iff₀ hB).mp hSmall
    simpa [mul_comm] using hh
  have hδ:δ≤C*(((D:ℝ)+1)*A):=by simpa only [mul_assoc] using hc D A hA
  have hDC:=actualOldNativeFinalCapDominatesFine432 step D K A hA
  have hd0:0≤d:=hDC.1
  have hdd:d≤δ:=hDC.2
  have hδ0:0≤δ:=hd0.trans hdd
  have hK:0≤(K:ℝ):=by positivity
  have h25:25*(K:ℝ)*δ≤25*(K:ℝ)*C*(((D:ℝ)+1)*A):=by
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hδ (show 0≤25*(K:ℝ) by positivity)
  have h25B:25*(K:ℝ)*C*(((D:ℝ)+1)*A)≤B*(((D:ℝ)+1)*A):=by
    apply mul_le_mul_of_nonneg_right _ hDA
    dsimp [B];linarith
  have hδB:C*(((D:ℝ)+1)*A)≤B*(((D:ℝ)+1)*A):=by
    apply mul_le_mul_of_nonneg_right _ hDA
    dsimp [B];nlinarith only [mul_nonneg hK hC]
  have h25τ:25*(K:ℝ)*δ<τ:=h25.trans_lt (h25B.trans_lt hBudget)
  have hδτ:δ<τ:=hδ.trans_lt (hδB.trans_lt hBudget)
  have hthree:3*(K:ℝ)*δ≤25*(K:ℝ)*δ:=by nlinarith only [mul_nonneg hK hδ0]
  have hthreed:3*(K:ℝ)*d≤3*(K:ℝ)*δ:=mul_le_mul_of_nonneg_left hdd (by positivity)
  have h25one:25*(K:ℝ)*δ<1:=h25τ.trans_le hτ1
  have h25Q:25*(K:ℝ)*δ<δQ:=h25τ.trans_le hτQ
  have hsq:(25*(K:ℝ)*δ)^2/2<δQ:=by
    have h25zero:0≤25*(K:ℝ)*δ:=by positivity
    have hmult:=mul_nonneg h25zero (sub_nonneg.mpr h25one.le)
    nlinarith only [h25Q,hmult,h25zero]
  exact ⟨hδ0,hthreed.trans_lt (hthree.trans_lt h25one),
    hthreed.trans_lt (hthree.trans_lt (h25τ.trans_le hτF)),h25one,
    hthree.trans_lt (h25τ.trans_le hτF),hsq,hδτ.trans_le hτL,hthree.trans_lt (h25τ.trans_le hτL)⟩

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeFinalCapDominatesFine432
#print axioms Step17Source.Occupied.Marked.actualOldNativeFinalMacroThreshold432
