import ActualOldNativeDetTailHalfWordShell432
/-! Exact original determinant windowTail coefficient sign and
one-half factor. Absolute half-price is bounded by the already
proved integral word half-price. Both reference/actual cases
retain their own actual selected matrix and actual window. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Matrix MeasureTheory Set XuGap.ActualPhysicalWindowResidual851
open scoped BigOperators
variable {E:Type}[Fintype E][DecidableEq E]
local notation "G"=>E×Fin 3
theorem actualOldNativeDetTailCoefficientAbs432
    (A Aflat:Matrix G G ℝ)(O Oflat:NativeWindowRoster G)
    (ref:Bool)(i x:G)(k:ℕ)(w:Fin k→G):
    |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k w)|
      =(1/2:ℝ)*|∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 (if ref then Aflat else A)
        (if ref then Oflat else O) u i x k w|:=by
  cases ref <;> simp [actualFirstPhysicalDeterminantNegativeLog432,actualFirstDeterminantNegativeLog432,
    abs_mul,abs_div,abs_pow]
theorem actualOldNativeDetTailCoefficientHalfShell432
    (A Aflat:Matrix G G ℝ)(O Oflat:NativeWindowRoster G)
    (ref:Bool)(d:G→G→ℝ)(σ C R S:ℝ)(hσ:0≤σ)(hC:0≤C)(hR:0≤R)(hS:0≤S)(hd:∀i j,0≤d i j)
    (hShell:∀i:G,∑j:G,Real.exp (-(σ/4)*d i j)≤S)
    (i:G)(k:ℕ)
    (hI:∀x:G,∀w:Fin k→G,
      |∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 (if ref then Aflat else A)
        (if ref then Oflat else O) u i x k w|≤
      C*R^k*Real.exp (-σ*(d i x+actualOldNativeDetWordDistance432 d x i k w))):
    (∑x:G,∑w:Fin k→G,
      Real.sqrt |actualFirstPhysicalDeterminantNegativeLog432 A Aflat O Oflat (.windowTail ref i x k w)| *
      Real.exp (σ/4*(d i x+actualOldNativeDetWordDistance432 d x i k w)))≤
      Real.sqrt C*S*(Real.sqrt R*S)^k:=by
  refine le_trans ?_ (actualOldNativeDetTailHalfShellFromIntegral432 (if ref then Aflat else A)
    (if ref then Oflat else O) d σ C R S hσ hC hR hS hd hShell i k hI)
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro w _
  rw [actualOldNativeDetTailCoefficientAbs432]
  apply mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt _) (Real.exp_nonneg _)
  linarith [abs_nonneg (∫u in Ioi (0:ℝ),actualFirstWindowResolventWord432 (if ref then Aflat else A)
    (if ref then Oflat else O) u i x k w)]
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailCoefficientAbs432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDetTailCoefficientHalfShell432
