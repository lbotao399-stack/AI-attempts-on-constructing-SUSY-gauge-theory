import XuGap.TupleLaw

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Integrating the complex readings and their complements
-/

open MeasureTheory

variable (r : XuGap.ActualU1FiniteRegulator)
  {W : Family r} {m : TupleMark r} {H L : ℝ} {xs : List (SourceRow r)}

def tupleIntegral (W : Family r) (m : TupleMark r) (xs l : List (SourceRow r))
    (S : Set r.gaugeConfig) :=
  ∫ U in S, markedTuple r W m xs l U ∂linkMeasure r.geometry.n

theorem tuple_budget (h : FiniteReading r (weighted r W))
    (a : tupleBorel r m) (b : tupleCap r m H) (p : rowSetBorel xs)
    {l : List (SourceRow r)} (q : rowSetBorel l)
    {S : Set r.gaugeConfig} {B : ℝ}
    (t : IntegrableOn (multiVariation r W xs l) S (linkMeasure r.geometry.n) ∧
       (∫ U in S, multiVariation r W xs l U ∂linkMeasure r.geometry.n) ≤ B) :
    IntegrableOn (markedTuple r W m xs l) S (linkMeasure r.geometry.n) ∧
      ‖tupleIntegral r W m xs l S‖ ≤ H * B := by
  have e := ae_of_all ((linkMeasure r.geometry.n).restrict S)
    (tuple_scale_bound r W m xs l · b)
  have f := Integrable.const_mul t.1 H
  have g := f.mono' (markedTuple_measurable r a h p q).aestronglyMeasurable e
  refine ⟨g,(norm_integral_le_integral_norm _).trans ?_⟩
  apply (integral_mono_ae g.norm f e).trans
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left t.2 b.1

theorem tuple_general (h : FiniteReading r (weighted r W))
    (a : tupleBorel r m) (b : tupleCap r m H) (p : rowSetBorel xs) (c : productCap r xs L)
    (l : List (Test r.slots)) (S : Set r.gaugeConfig) :
    IntegrableOn (markedTuple r W m xs (fixedRows r l)) S (linkMeasure r.geometry.n) ∧
      ‖tupleIntegral r W m xs (fixedRows r l) S‖ ≤
        H * (L * ∫ U in S, tensorLength r W xs.length l U ∂linkMeasure r.geometry.n) :=
  tuple_budget r h a b p (fixed_borel _) (general_tensor_integral r h p c l S)

theorem tuple_positive (a : tupleBorel r m) (b : tupleCap r m H)
    (p : rowSetBorel xs) (c : productCap r xs L)
    (l : List (Line r.geometry.n)) (S : Set r.gaugeConfig) :
    IntegrableOn (markedTuple r centeredSource m xs (fixedRows r (l.map Line.row))) S
      (linkMeasure r.geometry.n) ∧
    ‖tupleIntegral r centeredSource m xs (fixedRows r (l.map Line.row)) S‖ ≤
      H * (L * traceRadicals l xs.length (pairIntegral r S) (pairIntegral r S)) :=
  tuple_budget r (centered_source_reading r) a b p (fixed_borel _)
    (positive_tensor_integral r p c l S)

theorem tuple_split (h : FiniteReading r (weighted r W))
    (a : tupleBorel r m) (b : tupleCap r m H) (p : rowSetBorel xs) (c : productCap r xs L)
    (l : List (Test r.slots)) (S : Set r.gaugeConfig) :
    tupleIntegral r W m xs (fixedRows r l) S + tupleIntegral r W (1-m) xs (fixedRows r l) S =
      ∫ U in S, weighted r W U (letters (materialize xs U ++ l)) ∂linkMeasure r.geometry.n := by
  have f := (tuple_general r h a b p c l S).1
  have g := (tuple_general r h (tupleBorel_complement r a) b.complement p c l S).1
  rw [tupleIntegral,tupleIntegral,← integral_add f g]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by
    simp only [tuple_restore,fixedRows,materialize_fixed])

#print axioms XuGap.OriginalMeasure.Occupied.tuple_budget
#print axioms XuGap.OriginalMeasure.Occupied.tuple_general
#print axioms XuGap.OriginalMeasure.Occupied.tuple_positive
#print axioms XuGap.OriginalMeasure.Occupied.tuple_split

end XuGap.OriginalMeasure.Occupied
