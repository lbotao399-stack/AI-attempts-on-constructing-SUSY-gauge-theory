import XuGap.MassStability

noncomputable section
open scoped Matrix BigOperators ComplexConjugate
open Finset XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.OriginalMeasure.Occupied

/-!
# Simultaneous signed and absolute error in the original measure
-/

open MeasureTheory
variable {T E : Type} [MeasurableSpace T] {μ : Measure T}
    [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem integral_difference_price {f g : T → E} {h : T → ℝ}
    (a : Integrable f μ) (b : Integrable g μ) (c : Integrable h μ)
    (e : ∀ x, ‖f x - g x‖ ≤ h x) :
    ‖(∫ x, f x ∂μ) - (∫ x, g x ∂μ)‖ ≤ ∫ x, h x ∂μ := by
  rw [← integral_sub a b]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (a.sub b).norm c e)

variable (r : XuGap.ActualU1FiniteRegulator) {W : Family r} (w : FiniteReading r (weighted r W))
  (q : XuGap.ActualU1FiniteSourceRequest r) (d : InDomain r q) (S : Set r.gaugeConfig)
  {f g h : TupleMark r} {F G H : ℝ}
  (af : tupleBorel r f) (bf : tupleCap r f F)
  (ag : tupleBorel r g) (bg : tupleCap r g G)
  (ah : tupleBorel r h) (bh : tupleCap r h H)
  (e : ∀ U t, ‖f U t - g U t‖ ≤ ‖h U t‖)

include w d af bf ag bg ah bh e

theorem admitted_stability :
    ‖tupleIntegral r W f (occurrences q) [] S - tupleIntegral r W g (occurrences q) [] S‖ ≤
      massIntegral r W h (occurrences q) [] S ∧
    ‖massIntegral r W f (occurrences q) [] S - massIntegral r W g (occurrences q) [] S‖ ≤
      massIntegral r W h (occurrences q) [] S := by
  have u := (admitted_mass r w q d S ah bh).1
  constructor
  · exact integral_difference_price (admitted_tuple r q d af bf w S)
      (admitted_tuple r q d ag bg w S) u (tuple_difference r W _ _ e)
  · exact integral_difference_price (admitted_mass r w q d S af bf).1
      (admitted_mass r w q d S ag bg).1 u (fun U => by
        rw [Real.norm_eq_abs]
        exact mass_difference r W _ _ e U)

#print axioms XuGap.OriginalMeasure.Occupied.integral_difference_price
#print axioms XuGap.OriginalMeasure.Occupied.admitted_stability

end XuGap.OriginalMeasure.Occupied
