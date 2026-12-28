import XuGap.TupleEvents

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Positive budgets for any complex joint mark
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)
    {W : Family r} {xs l : List (SourceRow r)} {m : TupleMark r} {H L : ℝ}

def massIntegral (W : Family r) (m : TupleMark r) (xs l : List (SourceRow r))
    (S : Set r.gaugeConfig) :=
  ∫ U in S, markedMass r W m xs l U ∂linkMeasure r.geometry.n

theorem mass_price (w : FiniteReading r (weighted r W)) (a : tupleBorel r m) (b : tupleCap r m H)
    (p : rowSetBorel xs) (q : rowSetBorel l) {S : Set r.gaugeConfig}
    (t : IntegrableOn (multiVariation r W xs l) S (linkMeasure r.geometry.n)) :
    IntegrableOn (markedMass r W m xs l) S (linkMeasure r.geometry.n) ∧
    massIntegral r W m xs l S ≤
      H * ∫ U in S, multiVariation r W xs l U ∂linkMeasure r.geometry.n := by
  have d := dominated_budget (markedMass_measurable r a w p q)
    (mass_nonneg r _ _ _ _) (Integrable.const_mul t H) (mass_le r W b xs l)
  rwa [integral_const_mul] at d

theorem signed_le_mass (w : FiniteReading r (weighted r W)) (a : tupleBorel r m)
    (p : rowSetBorel xs) (q : rowSetBorel l) {S : Set r.gaugeConfig}
    (t : IntegrableOn (markedMass r W m xs l) S (linkMeasure r.geometry.n)) :
    ‖tupleIntegral r W m xs l S‖ ≤ massIntegral r W m xs l S := by
  have u := (markedTuple_measurable r a w p q).norm
  refine (norm_integral_le_integral_norm _).trans ?_
  exact (dominated_budget u (fun _ => norm_nonneg _) t (mass_dominates r W m xs l)).2

theorem mass_positive (a : tupleBorel r m) (b : tupleCap r m H)
    (p : rowSetBorel xs) (c : productCap r xs L) (y : List (Line r.geometry.n))
    (S : Set r.gaugeConfig) :
    IntegrableOn (markedMass r centeredSource m xs (fixedRows r (y.map Line.row))) S
      (linkMeasure r.geometry.n) ∧
    massIntegral r centeredSource m xs (fixedRows r (y.map Line.row)) S ≤
      H * (L * traceRadicals y xs.length (pairIntegral r S) (pairIntegral r S)) := by
  obtain ⟨f,g⟩ := positive_tensor_integral r p c y S
  obtain ⟨u,v⟩ := mass_price r (centered_source_reading r) a b p (fixed_borel _) f
  exact ⟨u,v.trans (mul_le_mul_of_nonneg_left g b.1)⟩

theorem mass_partition (A : Set ℝ) (h : MeasurableSet A)
    (w : FiniteReading r (weighted r W)) (p : rowSetBorel xs) (q : rowSetBorel l)
    {S : Set r.gaugeConfig} (t : IntegrableOn (multiVariation r W xs l) S (linkMeasure r.geometry.n)) :
    massIntegral r W (hitMark r A) xs l S + massIntegral r W (1-hitMark r A) xs l S =
      ∫ U in S, multiVariation r W xs l U ∂linkMeasure r.geometry.n := by
  have u := (mass_price r w (hit_borel r A h) (hit_cap r A) p q t).1
  have v := (mass_price r w (tupleBorel_complement r (hit_borel r A h))
    (miss_cap r A) p q t).1
  rw [massIntegral,massIntegral,← integral_add u v]
  exact integral_congr_ae (Filter.Eventually.of_forall (hit_partition r A W xs l))

#print axioms XuGap.OriginalMeasure.Occupied.mass_price
#print axioms XuGap.OriginalMeasure.Occupied.signed_le_mass
#print axioms XuGap.OriginalMeasure.Occupied.mass_positive
#print axioms XuGap.OriginalMeasure.Occupied.mass_partition

end XuGap.OriginalMeasure.Occupied
