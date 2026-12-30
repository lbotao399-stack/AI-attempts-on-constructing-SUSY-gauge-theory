import ActualFineHQuartic

/-! Dimension-free iterated ambient derivatives of the literal fine
raw Wilson polynomial. This uses the exact four-linear norm and
Mathlib's descFactorial derivative bound. Higher derivatives vanish
in ambient real link-matrix coordinates; they need NOT vanish in
nonlinear SU2 angle charts. Arbitrary unbounded raw inputs retain
the correct polynomial norm growth. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace Step18Aux.LocalHeat.Derivative
open Paper Matrix
open LocalHeat.Radial
open scoped BigOperators Matrix.Norms.L2Operator ContDiff
variable {N:ℕ+}

def fineDiagonal (N:ℕ+) : RawFine N→L[ℝ] (Fin 4→RawFine N) :=
  ContinuousLinearMap.pi fun _=>ContinuousLinearMap.id ℝ (RawFine N)

theorem fineDiagonal_apply (U:RawFine N) : fineDiagonal N U=(fun _=>U) := rfl

theorem fineDiagonal_norm (N:ℕ+) : ‖fineDiagonal N‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro U
  rw [one_mul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg U)).mpr fun i=>le_rfl

theorem fineDiagonal_apply_norm (U:RawFine N) : ‖fineDiagonal N U‖≤‖U‖ := by
  apply ((fineDiagonal N).le_opNorm U).trans
  exact mul_le_of_le_one_left (norm_nonneg U) (fineDiagonal_norm N)

theorem fineQuarticDiagonal_contDiff (cut:Paper.Lattice N) :
    ContDiff ℝ ∞ (fun U:RawFine N=>fineHQuarticCLM cut (fun _=>U)) :=
  ((fineHQuarticCLM cut).hasFTaylorSeriesUpTo_iteratedFDeriv.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).contDiff.comp (fineDiagonal N).contDiff

theorem quartic_diagonal_derivative_budget (cut:Paper.Lattice N) (m:ℕ) (U:RawFine N) :
    ‖iteratedFDeriv ℝ m (fun U:RawFine N=>fineHQuarticCLM cut (fun _=>U)) U‖≤
      ((Nat.descFactorial 4 m:ℕ):ℝ)*quarticCost*‖U‖^(4-m) := by
  let D:=fineDiagonal N
  let M:=fineHQuarticCLM cut
  change ‖iteratedFDeriv ℝ m (M ∘ D) U‖≤_
  have hM : ContDiff ℝ ∞ M := (M.hasFTaylorSeriesUpTo_iteratedFDeriv.of_le (show (∞ : ℕ∞ω) ≤ ω from le_top)).contDiff
  rw [D.iteratedFDeriv_comp_right hM U (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)]
  have hC:‖(iteratedFDeriv ℝ m M (D U)).compContinuousLinearMap (fun _=>D)‖≤
      ‖iteratedFDeriv ℝ m M (D U)‖ := by
    apply ((iteratedFDeriv ℝ m M (D U)).norm_compContinuousLinearMap_le (fun _=>D)).trans
    rw [Finset.prod_const]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (fineDiagonal_norm N))
  apply hC.trans
  have hM:=M.norm_iteratedFDeriv_le m (D U)
  rw [Fintype.card_fin] at hM
  apply hM.trans
  have h1:‖M‖≤quarticCost:=fineHQuarticCLM_norm cut
  have h2:‖D U‖≤‖U‖:=fineDiagonal_apply_norm U
  exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) (mul_nonneg (Nat.cast_nonneg _) quarticCost_nonneg)

/-- All positive ambient derivative orders, including m=1,…,6.
The constant H term has no positive-order derivatives. -/
theorem rawFineH_derivative_budget (cut:Paper.Lattice N) {m:ℕ} (hm:0<m) (U:RawFine N) :
    ‖iteratedFDeriv ℝ m (rawFineH cut) U‖≤
      ((Nat.descFactorial 4 m:ℕ):ℝ)*quarticCost*‖U‖^(4-m) := by
  rw [rawFineH_quartic]
  change ‖iteratedFDeriv ℝ m ((fun _ : RawFine N=>constantH N)+
    (fun U:RawFine N=>fineHQuarticCLM cut (fun _=>U))) U‖≤_
  have h₁ : ContDiff ℝ (m:ℕ∞ω) (fun _ : RawFine N=>constantH N) := contDiff_const
  have h₂ := (fineQuarticDiagonal_contDiff cut).of_le (show (m:ℕ∞ω)≤∞ from ENat.natCast_le_of_coe_top_le_withTop le_rfl _)
  rw [iteratedFDeriv_add h₁ h₂,iteratedFDeriv_const_of_ne (Nat.ne_of_gt hm)]
  simpa using quartic_diagonal_derivative_budget cut m U

theorem rawFineH_derivative_zero_above_four (cut:Paper.Lattice N) {m:ℕ} (hm:4<m) (U:RawFine N) :
    iteratedFDeriv ℝ m (rawFineH cut) U=0 := by
  have h:=rawFineH_derivative_budget cut (show 0<m by omega) U
  rw [Nat.descFactorial_eq_zero_iff_lt.mpr hm,Nat.cast_zero,zero_mul,zero_mul] at h
  exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))

theorem actual_SU2_ambient_H_derivative_budget (cut:Paper.Lattice N)
    {m:ℕ} (hm:0<m) (U:GaugeField (N*2)) :
    ‖iteratedFDeriv ℝ m (rawFineH cut) (embedRaw U)‖≤
      ((Nat.descFactorial 4 m:ℕ):ℝ)*quarticCost := by
  apply (rawFineH_derivative_budget cut hm (embedRaw U)).trans
  exact mul_le_of_le_one_right (mul_nonneg (Nat.cast_nonneg _) quarticCost_nonneg)
    (pow_le_one₀ (norm_nonneg _) (fine_SU2_base_norm U))

/-- Explicit first through sixth derivative budget without changing
the physical SU2 chart: 4,12,24,24,0,0 times the fixed quartic norm
cost. These are ambient derivatives at the actual fine-link point. -/
theorem actual_SU2_H_six_ambient (cut:Paper.Lattice N) (U:GaugeField (N*2)) :
    ‖iteratedFDeriv ℝ 1 (rawFineH cut) (embedRaw U)‖≤4*quarticCost ∧
    ‖iteratedFDeriv ℝ 2 (rawFineH cut) (embedRaw U)‖≤12*quarticCost ∧
    ‖iteratedFDeriv ℝ 3 (rawFineH cut) (embedRaw U)‖≤24*quarticCost ∧
    ‖iteratedFDeriv ℝ 4 (rawFineH cut) (embedRaw U)‖≤24*quarticCost ∧
    iteratedFDeriv ℝ 5 (rawFineH cut) (embedRaw U)=0 ∧
    iteratedFDeriv ℝ 6 (rawFineH cut) (embedRaw U)=0 := by
  refine ⟨?_,?_,?_,?_,rawFineH_derivative_zero_above_four cut (by decide) _,rawFineH_derivative_zero_above_four cut (by decide) _⟩
  · have h:=actual_SU2_ambient_H_derivative_budget cut (m:=1) (by decide) U
    norm_num [Nat.descFactorial] at h
    simpa using h
  · have h:=actual_SU2_ambient_H_derivative_budget cut (m:=2) (by decide) U
    norm_num [Nat.descFactorial] at h
    exact h
  · have h:=actual_SU2_ambient_H_derivative_budget cut (m:=3) (by decide) U
    norm_num [Nat.descFactorial] at h
    exact h
  · have h:=actual_SU2_ambient_H_derivative_budget cut (m:=4) (by decide) U
    norm_num [Nat.descFactorial] at h
    exact h

#print axioms fineDiagonal_norm
#print axioms quartic_diagonal_derivative_budget
#print axioms rawFineH_derivative_budget
#print axioms rawFineH_derivative_zero_above_four
#print axioms actual_SU2_ambient_H_derivative_budget
#print axioms actual_SU2_H_six_ambient
end Step18Aux.LocalHeat.Derivative
