import ActualOldSharpCutoffFinalMergedK432

/-! Actual comparative sharp scalar marker multiplies each
true whole final K, hence its existing per-basis positive
envelope remains valid. Exact actual one original merged
owner p, no new numerical hCost, and only true existing
seed reserve. Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]{K:Type}[DecidableEq K]
variable [LinearOrder (SignedSlot (Slot n))]
variable (D:ActualOldStartupFlagGeometry432 (n:=n))
variable (R:ActualOldMergedSelectedKRoster432 D K)

theorem actualOldSharpMergedKValueBasisBound432
    (η z:ℝ)(hz:0≤z∧z≤1)(U:Config n)
    (wholeK:K→OldInheritedExt432 n)(i:K)(A:Finset (SignedSlot (Slot n))):
    ‖actualOutputCoefficient A (actualOldSharpMergedKValue432 D R η z U wholeK i)‖≤
      ‖actualOutputCoefficient A (wholeK i)‖:=by
  unfold actualOldSharpMergedKValue432
  rw [actualOutputCoefficient_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (actualOldSharpMergedKScalarBound432 D R η z hz U i).1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (actualOldSharpMergedKScalarBound432 D R η z hz U i).2

theorem actualOldSharpMergedKMarkedValueBasisBound432
    (η z:ℝ)(hz:0≤z∧z≤1)(U:Config n)(p:OldPlaquetteIndex n)
    (wholeK:K→OldInheritedExt432 n)(i:K)(A:Finset (SignedSlot (Slot n))):
    ‖actualOutputCoefficient A
      ((actualOldSharpMergedKMarkedScalar432 D R η z U p i:ℂ) • wholeK i)‖≤
      ‖actualOutputCoefficient A (wholeK i)‖:=by
  rw [actualOutputCoefficient_smul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (actualOldSharpMergedKMarkedScalarBound432 D R η z hz U p i).1]
  exact mul_le_of_le_one_left (norm_nonneg _)
    (actualOldSharpMergedKMarkedScalarBound432 D R η z hz U p i).2

/-- On any already populated actual common chart cap p_i,A,
the comparative scalar is ≤1 independently of z∈[0,1] and
actual physical U. The same p-dependent original whole
K envelope remains, including original physical owner,
collar and repair roles. No altered per-owner covariance. -/
theorem actualOldSharpCommonChartKPrice432 {Chart:Type}
    (η:ℝ)(U:Chart→Config n)(wholeK:Chart→K→OldInheritedExt432 n)
    (price:K→Finset (SignedSlot (Slot n))→ℝ)
    (hPrice:∀v i A,‖actualOutputCoefficient A (wholeK v i)‖≤price i A):
    (∀z:ℝ,0≤z→z≤1→∀v i A,
      ‖actualOutputCoefficient A (actualOldSharpMergedKValue432 D R η z (U v) (wholeK v) i)‖≤price i A)∧
    (∀z:ℝ,0≤z→z≤1→∀v p i A,
      ‖actualOutputCoefficient A
        ((actualOldSharpMergedKMarkedScalar432 D R η z (U v) p i:ℂ) • wholeK v i)‖≤price i A):=by
  constructor
  · intro z hz0 hz1 v i A
    exact (actualOldSharpMergedKValueBasisBound432 D R η z ⟨hz0,hz1⟩
      (U v) (wholeK v) i A).trans (hPrice v i A)
  · intro z hz0 hz1 v p i A
    exact (actualOldSharpMergedKMarkedValueBasisBound432 D R η z ⟨hz0,hz1⟩
      (U v) p (wholeK v) i A).trans (hPrice v i A)

end
end Step17Source.Occupied.Marked
