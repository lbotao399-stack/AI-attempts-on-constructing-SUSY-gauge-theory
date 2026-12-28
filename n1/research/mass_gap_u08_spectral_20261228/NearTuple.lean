import XuGap.MassIntegral
import XuGap.SmallOriginal

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Punctured variation on arbitrary restrictions of Haar

Multiple hits of the punctured window are charged once. The origin
does not trigger the flag, even when the insertion detects zero modes.
-/

open MeasureTheory Filter Topology

variable (r : XuGap.ActualU1FiniteRegulator)
    {W : Family r} {xs l : List (SourceRow r)} {L : ℝ}

def nearMark (d : ℝ) := hitMark r (Set.Ioo 0 d)

theorem nearMark_borel (d : ℝ) : tupleBorel r (nearMark r d) :=
  hit_borel r _ measurableSet_Ioo

theorem nearMark_support (W : Family r) (xs l : List (SourceRow r)) (d : ℝ) (U : r.gaugeConfig) :
    markedMass r W (nearMark r d) xs l U ≤
      (nearFlag r d).indicator (multiVariation r W xs l) U := by
  by_cases a : U ∈ nearFlag r d
  · rw [Set.indicator_of_mem a]
    exact (mass_le r W (hit_cap r _) xs l U).trans_eq (one_mul _)
  rw [Set.indicator_of_not_mem a]
  apply le_of_eq
  apply tupleMass_empty
  intro t ht
  have h : ¬ hit (Set.Ioo 0 d) t := by
    rintro ⟨s,h,k⟩
    exact a ((near_iff r d U).mpr ⟨s,ht s h,k⟩)
  simp only [nearMark,hitMark,if_neg h]

theorem near_mass_price (w : FiniteReading r (weighted r W))
    (p : rowSetBorel xs) (q : rowSetBorel l) {S : Set r.gaugeConfig}
    (t : IntegrableOn (multiVariation r W xs l) S (linkMeasure r.geometry.n)) (d : ℝ) :
    IntegrableOn (markedMass r W (nearMark r d) xs l) S (linkMeasure r.geometry.n) ∧
    massIntegral r W (nearMark r d) xs l S ≤
      ∫ U in S ∩ nearFlag r d, multiVariation r W xs l U ∂linkMeasure r.geometry.n := by
  obtain ⟨h,k⟩ := dominated_budget (markedMass_measurable r (nearMark_borel r d) w p q)
    (mass_nonneg r _ _ _ _) (Integrable.indicator t (near_measurable r d))
    (nearMark_support r W xs l d)
  exact ⟨h,k.trans_eq (setIntegral_indicator (near_measurable r d))⟩

theorem near_mass_limit (w : FiniteReading r (weighted r W))
    (p : rowSetBorel xs) (q : rowSetBorel l) {S : Set r.gaugeConfig}
    (t : IntegrableOn (multiVariation r W xs l) S (linkMeasure r.geometry.n)) :
    Tendsto (fun d => massIntegral r W (nearMark r d) xs l S) (𝓝 0) (𝓝 0) :=
  vanishing_under_flag (near_measurable r) (near_empty_eventually r) t
    (fun d => mass_nonneg r W (nearMark r d) xs l)
    (fun d => markedMass_measurable r (nearMark_borel r d) w p q) (nearMark_support r W xs l)

theorem near_mass_positive (p : rowSetBorel xs) (c : productCap r xs L)
    (y : List (Line r.geometry.n)) (S : Set r.gaugeConfig) (d : ℝ) :
    massIntegral r centeredSource (nearMark r d) xs (fixedRows r (y.map Line.row)) S ≤
      L * traceRadicals y xs.length (pairIntegral r (S ∩ nearFlag r d))
        (pairIntegral r (S ∩ nearFlag r d)) :=
  (near_mass_price r (centered_source_reading r) p (fixed_borel _)
    (positive_tensor_integral r p c y S).1 d).2.trans (positive_tensor_integral r p c y _).2

#print axioms XuGap.OriginalMeasure.Occupied.nearMark_borel
#print axioms XuGap.OriginalMeasure.Occupied.nearMark_support
#print axioms XuGap.OriginalMeasure.Occupied.near_mass_price
#print axioms XuGap.OriginalMeasure.Occupied.near_mass_limit
#print axioms XuGap.OriginalMeasure.Occupied.near_mass_positive

end XuGap.OriginalMeasure.Occupied
