import XuGap.TraceTree
import XuGap.BorelTensor

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# A positive envelope for the simultaneous variation of a centered word

All marked tests can depend measurably on the gauge configuration.
Repeated heights, repeated positions and the origin are included.
-/

open MeasureTheory
variable {n : ℕ} {T : Type} [MeasurableSpace T] {μ : Measure T}

theorem integrate_traces (l : List (Line n)) (k : ℕ) {P Q : T → PairData n} {A B : PairData n}
    (p : FirstPairs μ P A) (q : FirstPairs μ Q B) :
    Integrable (fun t => traceRadicals l k (P t) (Q t)) μ ∧
    (∫ t, traceRadicals l k (P t) (Q t) ∂μ) ≤ traceRadicals l k A B := by
  induction k generalizing P Q A B with
  | zero => exact paired_integral p q l
  | succ k ih =>
    obtain ⟨u,a⟩ := ih p.trace q
    obtain ⟨v,b⟩ := ih p q.trace
    simp only [traceRadicals]
    exact ⟨u.add v,(integral_add u v).trans_le (add_le_add a b)⟩

variable (r : XuGap.ActualU1FiniteRegulator)

theorem tensor_square_bound (U : r.gaugeConfig) (k : ℕ) (l : List (Line r.geometry.n)) :
    tensorPower (weighted r centeredSource U) k (l.map Line.row) ≤
      traceProducts l k (activePairs r U) (activePairs r U) := by
  induction k generalizing l with
  | zero =>
    rw [tensor_at_zero,Complex.normSq_eq_norm_sq,weighted_apply,norm_mul,sourceFactor_norm]
    exact original_square r U l
  | succ k ih =>
    rw [tensor_tail,← traceProducts_step]
    exact sum_le_sum fun i _ => ih (coordinate i :: l)

theorem tensor_root_bound (U : r.gaugeConfig) (k : ℕ) (l : List (Line r.geometry.n)) :
    Real.sqrt (tensorPower (weighted r centeredSource U) k (l.map Line.row)) ≤
      traceRadicals l k (activePairs r U) (activePairs r U) :=
  (Real.sqrt_le_sqrt (tensor_square_bound r U k l)).trans
    (trace_to_first l k (active_nonneg r U) (active_nonneg r U))

def productCap (xs : List (SourceRow r)) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ U : r.gaugeConfig, gaugeDensity r.beta U ≠ 0 → lengthProduct (materialize xs U) ≤ L

def fixedRows (l : List (Test r.slots)) : List (SourceRow r) := l.map fun x _ => x

theorem positive_tensor_point {xs : List (SourceRow r)} {L : ℝ} (p : productCap r xs L)
    (l : List (Line r.geometry.n)) (U : r.gaugeConfig) :
    multiVariation r centeredSource xs (fixedRows r (l.map Line.row)) U ≤
      L * traceRadicals l xs.length (activePairs r U) (activePairs r U) := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [multi_zero r _ _ _ h]
    exact mul_nonneg p.1 (traceRadicals_nn _ _ _ _)
  rw [multiVariation,fixedRows,materialize_fixed]
  refine (tensor_variation h _ _ _ _).trans ?_
  have e : (materialize xs U).length = xs.length := by simp [materialize]
  rw [e]
  exact mul_le_mul (p.2 U h) (tensor_root_bound r U xs.length l) (Real.sqrt_nonneg _) p.1

theorem positive_tensor_integral {xs : List (SourceRow r)} {L : ℝ}
    (m : rowSetBorel xs) (p : productCap r xs L) (l : List (Line r.geometry.n))
    (S : Set r.gaugeConfig) :
    IntegrableOn (multiVariation r centeredSource xs (fixedRows r (l.map Line.row)))
      S (linkMeasure r.geometry.n) ∧
    (∫ U in S, multiVariation r centeredSource xs (fixedRows r (l.map Line.row)) U
      ∂linkMeasure r.geometry.n) ≤
      L * traceRadicals l xs.length (pairIntegral r S) (pairIntegral r S) := by
  obtain ⟨u,v⟩ := integrate_traces l xs.length (actual_first_pairs r S) (actual_first_pairs r S)
  have b := ((Budget.of_integral u v).scale p.1).weaken (positive_tensor_point r p l)
  exact b.integrate (multi_measurable r (centered_source_reading r) m (fixed_borel _))
    (multi_nonneg r _ _ _)

#print axioms XuGap.OriginalMeasure.Occupied.integrate_traces
#print axioms XuGap.OriginalMeasure.Occupied.tensor_square_bound
#print axioms XuGap.OriginalMeasure.Occupied.tensor_root_bound
#print axioms XuGap.OriginalMeasure.Occupied.positive_tensor_point
#print axioms XuGap.OriginalMeasure.Occupied.positive_tensor_integral

end XuGap.OriginalMeasure.Occupied
