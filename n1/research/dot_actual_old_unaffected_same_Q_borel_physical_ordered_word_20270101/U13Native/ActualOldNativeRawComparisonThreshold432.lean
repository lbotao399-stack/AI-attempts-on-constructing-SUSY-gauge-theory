import ActualOldNativeOriginalRawPlaquetteCompare432

/-! Fixed-L numerical choice for the true original raw fine comparison.
The input plaquette cap A is the original tlarge threshold, not a
separate small-field event. Constants are chosen after L,J and the
actual complete path-length K. The final coarse frame reserve grows
linearly with the actual radius D. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo

theorem actualOldNativeRawFineComparisonThreshold432(step:ActualOrdinaryHistoryStep)(K:ℕ)
    (δF:ℝ)(hF:0<δF):
    ∃ε:ℝ,0<ε ∧ ∀A:ℝ,0≤A→A<ε→
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<1 ∧
      3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A<δF:=by
  let C:ℝ:=18*(K:ℝ)*(2*((2*step.L+2*K+2:ℕ):ℝ)+2)
  have hC:0≤C:=by dsimp [C];positivity
  let ε:=min 1 δF/(1+C)
  have hpos:0<1+C:=by linarith
  have hmin:0<min 1 δF:=lt_min (by norm_num) hF
  refine ⟨ε,div_pos hmin hpos,?_⟩
  intro A hA hlt
  have hh:(1+C)*A<min 1 δF:=by
    have hh: A*(1+C)<min 1 δF:=(lt_div_iff₀ hpos).mp hlt
    simpa [mul_comm] using hh
  have hCA:C*A<min 1 δF:=by nlinarith only [hh,hA]
  have he:3*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A=C*A:=by
    unfold actualOldNativeRawFineComparisonChordCap432
    dsimp [C]
    ring
  rw [he]
  exact ⟨hCA.trans_le (min_le_left _ _),hCA.trans_le (min_le_right _ _)⟩

def actualOldNativeOriginalWeakComparisonQCap432(step:ActualOrdinaryHistoryStep)(K:ℕ)(A:ℝ):ℝ:=
  50*(K:ℝ)*actualOldNativeRawFineComparisonChordCap432 step K A

def actualOldNativeOriginalWeakComparisonDelta432(step:ActualOrdinaryHistoryStep)(K:ℕ)(A:ℝ):ℝ:=
  (8*(step.L:ℝ)+1)*actualOldNativeRawFineComparisonChordCap432 step K A+
    actualOldNativeOriginalWeakComparisonQCap432 step K A+A

def actualOldNativeOriginalWeakComparisonFinalCap432(step:ActualOrdinaryHistoryStep)(D K:ℕ)(A:ℝ):ℝ:=
  actualOldNativeOriginalWeakComparisonDelta432 step K A+
    24*(actualOldNativeOriginalWeakComparisonQCap432 step K A+A)*(2*(D:ℝ)+2)

theorem actualOldNativeOriginalWeakComparisonLinearRadius432(step:ActualOrdinaryHistoryStep)(K:ℕ):
    ∃C:ℝ,0≤C ∧ ∀D:ℕ,∀A:ℝ,0≤A→
      actualOldNativeOriginalWeakComparisonFinalCap432 step D K A≤C*((D:ℝ)+1)*A:=by
  let P:=actualOldNativeRawFineComparisonChordCap432 step K 1
  let B:=actualOldNativeOriginalWeakComparisonQCap432 step K 1
  let Δ:=actualOldNativeOriginalWeakComparisonDelta432 step K 1
  have hP:0≤P:=by dsimp [P,actualOldNativeRawFineComparisonChordCap432];positivity
  have hB:0≤B:=by
    change 0≤50*(K:ℝ)*P
    positivity
  have hΔ:0≤Δ:=by
    change 0≤(8*(step.L:ℝ)+1)*P+B+1
    positivity
  let C:=Δ+48*(B+1)
  have hC:0≤C:=by dsimp [C];positivity
  refine ⟨C,hC,?_⟩
  intro D A hA
  have hd:0≤(D:ℝ):=by positivity
  have he:actualOldNativeOriginalWeakComparisonFinalCap432 step D K A=
      Δ*A+48*(B+1)*((D:ℝ)+1)*A:=by
    dsimp [actualOldNativeOriginalWeakComparisonFinalCap432,
      actualOldNativeOriginalWeakComparisonDelta432,actualOldNativeOriginalWeakComparisonQCap432,
      actualOldNativeRawFineComparisonChordCap432,Δ,B]
    ring
  rw [he]
  dsimp [C]
  have hn:0≤Δ*(D:ℝ)*A:=by positivity
  nlinarith only [hn]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeRawFineComparisonThreshold432
#print axioms Step17Source.Occupied.Marked.actualOldNativeOriginalWeakComparisonLinearRadius432
