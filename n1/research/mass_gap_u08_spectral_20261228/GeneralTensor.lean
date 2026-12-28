import XuGap.PositiveTensor
import XuGap.FullResponse

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Unrestricted finite raw and centered lists

The first list varies measurably with the history. Fixed spectators
are arbitrary. Marking every row and summing over a spectator's
height recovers an uncut history-dependent spectator.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)
    {W : Family r} {xs : List (SourceRow r)} {L : ℝ}

theorem tensor_continuous (h : FiniteReading r (weighted r W)) (k : ℕ) (l : List (Test r.slots)) :
    Continuous (fun U => tensorPower (weighted r W U) k l) := by
  induction k generalizing l with
  | zero =>
    simp only [tensor_at_zero]
    exact Complex.continuous_normSq.comp (h.fixed _).continuous
  | succ k ih =>
    simp only [tensor_tail]
    exact continuous_finset_sum _ fun i _ => ih (unitRow i :: l)

def tensorLength (W : Family r) (k : ℕ) (l : List (Test r.slots)) (U : r.gaugeConfig) :=
  Real.sqrt (tensorPower (weighted r W U) k l)

theorem tensor_integrable (h : FiniteReading r (weighted r W)) (k : ℕ) (l : List (Test r.slots))
    (S : Set r.gaugeConfig) :
    IntegrableOn (tensorLength r W k l) S (linkMeasure r.geometry.n) := by
  letI := links_probability r.geometry.n
  have c : Continuous (tensorLength r W k l) :=
    Real.continuous_sqrt.comp (tensor_continuous r h k l)
  exact (c.integrable_of_hasCompactSupport (μ := linkMeasure r.geometry.n)
    (HasCompactSupport.of_compactSpace _)).integrableOn

theorem product_fixed (l : List (Test r.slots)) :
    productCap r (fixedRows r l) (lengthProduct l) := by
  refine ⟨lengthProduct_nn _,fun U _ => ?_⟩
  rw [fixedRows,materialize_fixed]

theorem tensor_cap (W : Family r) (p : productCap r xs L) (l : List (Test r.slots))
    (U : r.gaugeConfig) :
    multiVariation r W xs (fixedRows r l) U ≤ L * tensorLength r W xs.length l U := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [multi_zero r _ _ _ h]
    exact mul_nonneg p.1 (Real.sqrt_nonneg _)
  rw [multiVariation,fixedRows,materialize_fixed]
  refine (tensor_variation h _ _ _ _).trans ?_
  rw [show (materialize xs U).length = xs.length by simp [materialize]]
  exact mul_le_mul_of_nonneg_right (p.2 U h) (Real.sqrt_nonneg _)

theorem general_tensor_integral (h : FiniteReading r (weighted r W)) (m : rowSetBorel xs)
    (p : productCap r xs L) (l : List (Test r.slots)) (S : Set r.gaugeConfig) :
    IntegrableOn (multiVariation r W xs (fixedRows r l)) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, multiVariation r W xs (fixedRows r l) U ∂linkMeasure r.geometry.n) ≤
      L * ∫ U in S, tensorLength r W xs.length l U ∂linkMeasure r.geometry.n := by
  have d := dominated_budget (multi_measurable r h m (fixed_borel l)) (multi_nonneg r _ _ _)
    (Integrable.const_mul (tensor_integrable r h _ l S) L) (tensor_cap r W p l)
  rwa [integral_const_mul] at d

#print axioms XuGap.OriginalMeasure.Occupied.tensor_continuous
#print axioms XuGap.OriginalMeasure.Occupied.tensor_integrable
#print axioms XuGap.OriginalMeasure.Occupied.product_fixed
#print axioms XuGap.OriginalMeasure.Occupied.tensor_cap
#print axioms XuGap.OriginalMeasure.Occupied.general_tensor_integral

end XuGap.OriginalMeasure.Occupied
