import ActualOldNativePhysicalWindowResidualUnified432
import OriginalActualRowColQuadratic851
import Mathlib.Tactic

/-! True principal column residual is zero inside ITS window, and
outside every numerical entry must span the real exterior distance.
The exponential row/column residual price is derived, not supplied. -/
namespace XuGap.ActualPhysicalWindowDecay851
open Matrix ActualPhysicalWindowResidual851 ActualPrincipalPathPower851 ActualRowColQuadratic851
open scoped BigOperators
noncomputable section
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualWeightedResidualEntry (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)
    (d:G→G→ℝ)(ρ R:ℝ)(hρ:0≤ρ)
    (htri:∀ i j k,d i j≤d i k+d k j)(hmargin:∀ i j,j∉O.patch i→R≤d j i)(j i:G):
    weightAbs d ρ (actualDefect A O u) j i≤Real.exp (-ρ*R)*
      (weightAbs d (2*ρ) (A+u•(1:Matrix G G ℝ))*weightAbs d (2*ρ) (actualRtilde A O u)) j i:=by
  by_cases hj:j∈O.patch i
  · have he:=actualWindowDefectInside A hA O u hu i j hj
    change |actualDefect A O u j i| *Real.exp (ρ*d j i)≤_
    rw [he,abs_zero,zero_mul]
    apply mul_nonneg (Real.exp_nonneg _)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (weightAbsNonneg _ _ _ _ _) (weightAbsNonneg _ _ _ _ _))
  · rw [show weightAbs d ρ (actualDefect A O u) j i=
       weightAbs d ρ ((A+u•(1:Matrix G G ℝ))*actualRtilde A O u) j i by
       unfold weightAbs; rw [actualWindowDefectOutside A O u i j hj]]
    have hdist:=hmargin i j hj
    have hprice:Real.exp (ρ*d j i)≤Real.exp (-ρ*R)*Real.exp ((2*ρ)*d j i):=by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hdist hρ]
    calc
      _≤Real.exp (-ρ*R)*weightAbs d (2*ρ) ((A+u•(1:Matrix G G ℝ))*actualRtilde A O u) j i:=by
        unfold weightAbs
        calc
          _≤|((A+u•(1:Matrix G G ℝ))*actualRtilde A O u) j i| *
               (Real.exp (-ρ*R)*Real.exp ((2*ρ)*d j i)):=mul_le_mul_of_nonneg_left hprice (abs_nonneg _)
          _=_:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (actualWeightedMultiply d (2*ρ) (by positivity) htri _ _ j i) (Real.exp_nonneg _)

omit [DecidableEq G] in
theorem actualWeightPriceRow (d:G→G→ℝ)(c K:ℝ)(A:Matrix G G ℝ):
    (∀ i,∑ j:G,weightAbs d c A i j≤K)↔rowCap (weightAbs d c A) K:=by
  have he:∀ i j,|weightAbs d c A i j|=weightAbs d c A i j:=fun i j=>abs_of_nonneg (weightAbsNonneg d c A i j)
  simp only [rowCap,he]

omit [DecidableEq G] in
theorem actualWeightPriceCol (d:G→G→ℝ)(c K:ℝ)(A:Matrix G G ℝ):
    (∀ j,∑ i:G,weightAbs d c A i j≤K)↔colCap (weightAbs d c A) K:=by
  have he:∀ i j,|weightAbs d c A i j|=weightAbs d c A i j:=fun i j=>abs_of_nonneg (weightAbsNonneg d c A i j)
  simp only [colCap,he]

theorem actualWeightedResidualRowCol (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)
    (d:G→G→ℝ)(ρ R BA BR:ℝ)(hρ:0≤ρ)(hBA:0≤BA)(hBR:0≤BR)
    (htri:∀ i j k,d i j≤d i k+d k j)(hmargin:∀ i j,j∉O.patch i→R≤d j i)
    (haR:∀ i,∑ j:G,weightAbs d (2*ρ) (A+u•(1:Matrix G G ℝ)) i j≤BA)
    (haC:∀ j,∑ i:G,weightAbs d (2*ρ) (A+u•(1:Matrix G G ℝ)) i j≤BA)
    (hrR:∀ i,∑ j:G,weightAbs d (2*ρ) (actualRtilde A O u) i j≤BR)
    (hrC:∀ j,∑ i:G,weightAbs d (2*ρ) (actualRtilde A O u) i j≤BR):
    (∀ i,∑ j:G,weightAbs d ρ (actualDefect A O u) i j≤Real.exp (-ρ*R)*(BA*BR)) ∧
    (∀ j,∑ i:G,weightAbs d ρ (actualDefect A O u) i j≤Real.exp (-ρ*R)*(BA*BR)):=by
  let W:=weightAbs d (2*ρ) (A+u•(1:Matrix G G ℝ))
  let V:=weightAbs d (2*ρ) (actualRtilde A O u)
  have hR:rowCap (W*V) (BA*BR):=actualAbsRowMul W V BA BR hBA hBR
    ((actualWeightPriceRow _ _ _ _).mp haR) ((actualWeightPriceRow _ _ _ _).mp hrR)
  have hC:colCap (W*V) (BA*BR):=actualAbsColMul W V BA BR hBA hBR
    ((actualWeightPriceCol _ _ _ _).mp haC) ((actualWeightPriceCol _ _ _ _).mp hrC)
  constructor
  · intro j
    calc
      _≤∑ i:G,Real.exp (-ρ*R)*(W*V) j i:=
        Finset.sum_le_sum (fun i _=>actualWeightedResidualEntry A hA O u hu d ρ R hρ htri hmargin j i)
      _≤Real.exp (-ρ*R)*(BA*BR):=by
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (Finset.sum_le_sum (fun i _=>le_abs_self _)).trans (hR j)
  · intro i
    calc
      _≤∑ j:G,Real.exp (-ρ*R)*(W*V) j i:=
        Finset.sum_le_sum (fun j _=>actualWeightedResidualEntry A hA O u hu d ρ R hρ htri hmargin j i)
      _≤Real.exp (-ρ*R)*(BA*BR):=by
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (Finset.sum_le_sum (fun j _=>le_abs_self _)).trans (hC i)

omit [DecidableEq G] in
theorem actualWeightedToRowCol (A:Matrix G G ℝ)(d:G→G→ℝ)(ρ K:ℝ)
    (hρ:0≤ρ)(hd:∀ i j,0≤d i j)
    (hr:∀ i,∑ j:G,weightAbs d ρ A i j≤K)
    (hc:∀ j,∑ i:G,weightAbs d ρ A i j≤K):rowCap A K ∧ colCap A K:=by
  have hp:∀ i j,|A i j|≤weightAbs d ρ A i j:=by
    intro i j
    exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (mul_nonneg hρ (hd i j)))
  exact ⟨fun i=>(Finset.sum_le_sum (fun j _=>hp i j)).trans (hr i),
    fun j=>(Finset.sum_le_sum (fun i _=>hp i j)).trans (hc j)⟩

end
end XuGap.ActualPhysicalWindowDecay851
#print axioms XuGap.ActualPhysicalWindowDecay851.actualWeightedResidualEntry
#print axioms XuGap.ActualPhysicalWindowDecay851.actualWeightPriceRow
#print axioms XuGap.ActualPhysicalWindowDecay851.actualWeightPriceCol
#print axioms XuGap.ActualPhysicalWindowDecay851.actualWeightedResidualRowCol
#print axioms XuGap.ActualPhysicalWindowDecay851.actualWeightedToRowCol
