import XuGap.SharpContact
import XuGap.SmallOriginal

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Uniform contact price on the exact vacuum law

The variation at the origin and at all positive heights together
costs at most the product of the two row lengths. On a flag the
price is multiplied by its original vacuum probability.
-/

open MeasureTheory
variable (r : XuGap.ActualU1FiniteRegulator)

def contactVariation (x : SourceRow r) (y : Test r.slots) (U : r.gaugeConfig) :=
  ∑ s ∈ heights r U, ‖readingAt r bareSource x [y] U s - readingAt r centeredSource x [y] U s‖

variable {x : SourceRow r} {L : ℝ}

theorem contact_measurable (hx : Measurable x) (y : Test r.slots) :
    Measurable (contactVariation r x y) := by
  unfold contactVariation
  apply measurable_height_sum
  intro s hs
  exact ((reading_measurable r (bare_source_reading r) hx _ hs).sub
    (reading_measurable r (centered_source_reading r) hx _ hs)).norm

theorem contact_point_price (b : HasRowBound r x L) (y : Test r.slots)
    (U : r.gaugeConfig) :
    contactVariation r x y U ≤ L * rowLength y * normalizedWeight r U := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [contactVariation,off_heights r h,sum_empty]
    exact mul_nonneg (mul_nonneg b.1 (rowLength_nn _)) (normalized_nonneg r U)
  simp only [contactVariation,original_contact,add_sub_cancel_left,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (normalized_nonneg r U),← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right ((contact_variation h _ (x U) y).trans
    (mul_le_mul_of_nonneg_right (b.2 U h) (rowLength_nn _))) (normalized_nonneg r U)

theorem contact_integrated (hx : Measurable x) (b : HasRowBound r x L) (y : Test r.slots)
    (S : Set r.gaugeConfig) :
    IntegrableOn (contactVariation r x y) S (linkMeasure r.geometry.n) ∧
    (∫ U in S, contactVariation r x y U ∂linkMeasure r.geometry.n) ≤
      L * rowLength y * pairIntegral r S [] := by
  have p := pair_integrable r [] S
  rw [pair_empty] at p
  have t := dominated_budget (contact_measurable r hx y)
    (fun _ => sum_nonneg fun _ _ => norm_nonneg _)
    (Integrable.const_mul p (L * rowLength y)) (contact_point_price r b y)
  rw [pairIntegral,pair_empty]
  rwa [integral_const_mul] at t

theorem global_contact (hx : Measurable x) (b : HasRowBound r x L) (y : Test r.slots) :
    (∫ U, contactVariation r x y U ∂linkMeasure r.geometry.n) ≤ L * rowLength y := by
  have t := (contact_integrated r hx b y Set.univ).2
  rwa [Measure.restrict_univ,pair_normalized,mul_one] at t

theorem opposite_raw (x y : Line r.geometry.n) (p : y.sign = -x.sign)
    (U : r.gaugeConfig) (s : ℝ) :
    readingAt r bareSource (fun _ => x.row) [y.row] U s =
      readingAt r centeredSource (fun _ => x.row) [y.row] U s := by
  by_cases h : gaugeDensity r.beta U = 0
  · rw [readingAt,readingAt,reading_off r h,reading_off r h]
  have e : x.sign ≠ 0 := by
    intro hx
    have d := x.square
    rw [hx,zero_mul] at d
    exact zero_ne_one d
  have q := y.chiral
  rw [p] at q
  rw [original_contact,contactAt,contact_same h s e x.chiral q,zero_mul,add_zero]

#print axioms XuGap.OriginalMeasure.Occupied.contact_measurable
#print axioms XuGap.OriginalMeasure.Occupied.contact_point_price
#print axioms XuGap.OriginalMeasure.Occupied.contact_integrated
#print axioms XuGap.OriginalMeasure.Occupied.global_contact
#print axioms XuGap.OriginalMeasure.Occupied.opposite_raw

end XuGap.OriginalMeasure.Occupied
