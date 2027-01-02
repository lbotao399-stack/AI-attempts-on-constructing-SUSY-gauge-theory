import Su2Construction.TestData
import XuGap.ActualD01SpectralProjection

/-! The two vacuum integrals and the geometric cost of the complete source array. All slots use the original order. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 480000
set_option maxRecDepth 4400

variable {k d n : ℕ} {r : FixedRegulator} {m t u : ℝ}

def massExpense (r : FixedRegulator) : ℝ :=
  massZ r 1 * ((slotCount r.geometry.n).factorial:ℝ) / massZ r 0

def massPrice (r : FixedRegulator) : ℝ :=
  massExpense r * (1 + massExpense r) * (slotCount r.geometry.n:ℝ)

theorem expense_nonnegative (r : FixedRegulator) : 0 ≤ massExpense r := by
  have h₀ := actual_partition_pos r
  have h₁ := massZ_pos r 1 one_pos
  have h₂ := Nat.factorial_pos (slotCount r.geometry.n)
  unfold massExpense
  positivity

theorem price_nonnegative (r : FixedRegulator) : 0 ≤ massPrice r := by
  have h := expense_nonnegative r
  unfold massPrice
  positivity

def temporaryMass (r : FixedRegulator) : ℝ :=
  min 1 r.spacing /
    ((r.geometry.n : ℝ)^r.geometry.n * (1 + 2^slotCount r.geometry.n * massPrice r))

def coordinateWord (r : FixedRegulator) (I : Finset (Fin (slotCount r.geometry.n))) :
    SourcePolynomial r :=
  insertion r (fun _ => 1) (fun _ j =>
    Pi.single ((slotOrder r.geometry.n).symm ((I.orderEmbOfFin rfl) j)) 1)

def massVariation (r : FixedRegulator) (P : SourcePolynomial r) (S : Set r.gaugeConfig) : ℝ :=
  ∫ U in S, ‖testDensity r (temporaryMass r) P U /
      denominator (n := r.geometry.n) r.beta (temporaryMass r) -
    testDensity r 0 P U / denominator (n := r.geometry.n) r.beta 0‖
    ∂linkMeasure r.geometry.n

end XuGap.Su2Construction
end
