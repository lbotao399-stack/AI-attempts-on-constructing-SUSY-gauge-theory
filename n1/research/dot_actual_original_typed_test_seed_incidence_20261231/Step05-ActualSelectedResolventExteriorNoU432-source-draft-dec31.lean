import OriginalActualPhysicalWindowDecay851

/-! Sharpen original selected resolvent exterior defect: diagonal
uI term is identically zero outside each OWN principal window,
so weighted defect price uses original A alone, not A+uI.
With inverse column cap ~1/(M+u), this preserves integrable
large-u tails after another actual inverse. No new covariance. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualPhysicalWindowResidual851 XuGap.ActualPhysicalWindowDecay851
  XuGap.ActualPrincipalPathPower851 XuGap.ActualRowColQuadratic851
open scoped BigOperators
variable {G:Type}[Fintype G][DecidableEq G]

theorem actualSelectedDefectExteriorNoU432
    (A:Matrix G G ℝ)(O:NativeWindowRoster G)(u:ℝ)(i j:G)
    (hj:j∉O.patch i):
    actualDefect A O u j i=(A*actualRtilde A O u) j i:=by
  rw [actualWindowDefectOutside A O u i j hj,Matrix.add_mul,Matrix.smul_mul_assoc,Matrix.one_mul]
  simp [Matrix.add_apply,Matrix.smul_apply,actualExteriorColumn A O u i j hj]

theorem actualSelectedWeightedDefectEntryNoU432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)
    (d:G→G→ℝ)(ρ D:ℝ)(hρ:0≤ρ)
    (htri:∀i j k,d i j≤d i k+d k j)
    (hmargin:∀i j,j∉O.patch i→D≤d j i)(j i:G):
    weightAbs d ρ (actualDefect A O u) j i≤
      Real.exp (-ρ*D)*
        (weightAbs d (2*ρ) A*weightAbs d (2*ρ) (actualRtilde A O u)) j i:=by
  by_cases hj:j∈O.patch i
  · have he:=actualWindowDefectInside A hA O u hu i j hj
    change |actualDefect A O u j i|*Real.exp (ρ*d j i)≤_
    rw [he,abs_zero,zero_mul]
    apply mul_nonneg (Real.exp_nonneg _)
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg (fun k _=>mul_nonneg (weightAbsNonneg _ _ _ _ _) (weightAbsNonneg _ _ _ _ _))
  · rw [show weightAbs d ρ (actualDefect A O u) j i=
      weightAbs d ρ (A*actualRtilde A O u) j i by
      unfold weightAbs; rw [actualSelectedDefectExteriorNoU432 A O u i j hj]]
    have hdist:=hmargin i j hj
    have hprice:Real.exp (ρ*d j i)≤Real.exp (-ρ*D)*Real.exp ((2*ρ)*d j i):=by
      rw [←Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith only [mul_le_mul_of_nonneg_left hdist hρ]
    calc
      _≤Real.exp (-ρ*D)*weightAbs d (2*ρ) (A*actualRtilde A O u) j i:=by
        unfold weightAbs
        calc
          _≤|((A*actualRtilde A O u) j i)|*
            (Real.exp (-ρ*D)*Real.exp ((2*ρ)*d j i)):=
              mul_le_mul_of_nonneg_right hprice (abs_nonneg _)
          _=_:=by ring
      _≤_:=mul_le_mul_of_nonneg_left (actualWeightedMultiply d (2*ρ) (by positivity)
        htri _ _ j i) (Real.exp_nonneg _)

theorem actualSelectedWeightedDefectRowColNoU432
    (A:Matrix G G ℝ)(hA:A.PosDef)(O:NativeWindowRoster G)(u:ℝ)(hu:0≤u)
    (d:G→G→ℝ)(ρ D BA BR:ℝ)(hρ:0≤ρ)(hBA:0≤BA)(hBR:0≤BR)
    (htri:∀i j k,d i j≤d i k+d k j)
    (hmargin:∀i j,j∉O.patch i→D≤d j i)
    (haR:∀i,∑j:G,weightAbs d (2*ρ) A i j≤BA)
    (haC:∀j,∑i:G,weightAbs d (2*ρ) A i j≤BA)
    (hrR:∀i,∑j:G,weightAbs d (2*ρ) (actualRtilde A O u) i j≤BR)
    (hrC:∀j,∑i:G,weightAbs d (2*ρ) (actualRtilde A O u) i j≤BR):
    (∀i,∑j:G,weightAbs d ρ (actualDefect A O u) i j≤Real.exp (-ρ*D)*(BA*BR)) ∧
    (∀j,∑i:G,weightAbs d ρ (actualDefect A O u) i j≤Real.exp (-ρ*D)*(BA*BR)):=by
  let W:=weightAbs d (2*ρ) A
  let V:=weightAbs d (2*ρ) (actualRtilde A O u)
  have hR:rowCap (W*V) (BA*BR):=actualAbsRowMul W V BA BR hBA hBR
    ((actualWeightPriceRow _ _ _ _).mp haR) ((actualWeightPriceRow _ _ _ _).mp hrR)
  have hC:colCap (W*V) (BA*BR):=actualAbsColMul W V BA BR hBA hBR
    ((actualWeightPriceCol _ _ _ _).mp haC) ((actualWeightPriceCol _ _ _ _).mp hrC)
  constructor
  · intro j
    calc
      _≤∑i:G,Real.exp (-ρ*D)*(W*V) j i:=
        Finset.sum_le_sum (fun i _=>actualSelectedWeightedDefectEntryNoU432 A hA O u hu
          d ρ D hρ htri hmargin j i)
      _≤Real.exp (-ρ*D)*(BA*BR):=by
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (Finset.sum_le_sum (fun i _=>le_abs_self _)).trans (hR j)
  · intro i
    calc
      _≤∑j:G,Real.exp (-ρ*D)*(W*V) j i:=
        Finset.sum_le_sum (fun j _=>actualSelectedWeightedDefectEntryNoU432 A hA O u hu
          d ρ D hρ htri hmargin j i)
      _≤Real.exp (-ρ*D)*(BA*BR):=by
        rw [←Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
        exact (Finset.sum_le_sum (fun j _=>le_abs_self _)).trans (hC i)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualSelectedWeightedDefectRowColNoU432
