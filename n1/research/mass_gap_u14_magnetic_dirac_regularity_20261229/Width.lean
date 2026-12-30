import Regularity.TwoScales

/-!
# An integer choice that does not shrink the magnetic patch more than required
-/
noncomputable section
namespace XuGap.MagneticGrid.Regularity
open scoped InnerProductSpace BigOperators ContDiff
set_option maxHeartbeats 700000
set_option maxRecDepth 5000
set_option synthInstance.maxHeartbeats 180000
open Filter Topology MeasureTheory
open Matrix
open scoped Matrix.L2OpNorm ComplexConjugate
open XuGap.NativePTransitions947
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.MagneticSpin947 (Spin)
open XuGap.ActualFiniteSU2OverlapU01 (gammaSpin SU2 fundamental colorBasis)
open UnitAddTorus
open XuGap.NativePTransitions947 (Vec Shift)
open XuGap.MagneticMixedDerivatives947 (e)
open XuGap.NativeGridCells947 (unitMeasure unitCell unitMeasure_probability)


variable {δ c D Q W P n m : ℝ} {N : ℕ}

def inverseRadius (P δ : ℝ) (M N : ℕ) := M + ⌈P / δ^N⌉₊ + 1

theorem width_bounds (N M : ℕ) (g : 0 < P) (p : 0 < δ) (q : δ ≤ 1) :
    M ≤ inverseRadius P δ M N ∧
    P < (inverseRadius P δ M N:ℝ)*δ^N ∧
    (inverseRadius P δ M N:ℝ)*δ^N ≤ P + M + 2 := by
  let k := ⌈P / δ^N⌉₊
  have h : 0 < δ^N := pow_pos p _
  have v : δ^N ≤ 1 := pow_le_one₀ p.le q
  have a : P ≤ (k:ℝ)*δ^N := (div_le_iff₀ h).mp (Nat.le_ceil _)
  have b : (k:ℝ)*δ^N < (P/δ^N+1)*δ^N :=
    mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (show 0 ≤ P/δ^N by positivity)) h
  rw [add_mul,div_mul_cancel₀ _ h.ne',one_mul] at b
  change M ≤ M+k+1 ∧ P < (↑(M+k+1):ℝ)*δ^N ∧ (↑(M+k+1):ℝ)*δ^N ≤ P+M+2
  push_cast
  refine ⟨by omega,?_,?_⟩
  · linarith only [a,h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) M) h.le]
  linarith only [b,v,mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) M) v]

#print axioms XuGap.MagneticGrid.Regularity.inverseRadius
#print axioms XuGap.MagneticGrid.Regularity.width_bounds

end XuGap.MagneticGrid.Regularity
