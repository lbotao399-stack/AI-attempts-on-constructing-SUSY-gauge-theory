import RoughHarmonic.Words

/-!
# The marked estimate for two retained lines

All parameters, including both height families, the conditional law and
the marked word, are on a single outer space. The conditions on the two
height reads are required only on the event being estimated.
-/
open MeasureTheory
namespace RoughHarmonic

theorem two_line_integral
    {Θ Ω I J : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω] [Fintype I] [Fintype J]
    {μ : Measure Θ} [IsFiniteMeasure μ] (ν : Θ → Measure Ω) [∀ x, IsProbabilityMeasure (ν x)]
    {a ρ : ℝ} (L H : Quartet Θ a ρ) (w : Θ → ℝ) (event : Set Θ)
    (z : Θ → Ω → I → ℂ) (t : Θ → Ω → J → ℂ) (m : Θ → Ω → I → J → ℂ)
    (r κ b D V : ℝ) (ha : 0 < a) (hr : 0 < r) (hκ : 0 < κ)
    (hb : 0 ≤ b) (hD : 0 ≤ D) (hw : ∀ y, 0 ≤ w y)
    (hv : Integrable (fun y => w y * lowPf L H y) μ)
    (hd : MeasurableSet (exceptional L H κ r))
    (hbad : μ.real (exceptional L H κ r) ≤ r^4/4)
    (he : MeasurableSet event) (hvol : μ.real event ≤ V)
    (htest : ∀ x ∈ event, LocalTest μ w x r)
    (hheight : ∀ x ∈ event, H.s x ^ 2 + ρ^2 ≤ D)
    (hl : ∀ x ∈ event, 0 ≤ L.d x)
    (hz : ∀ x ∈ event, ∀ y, HeightRead (z x y) (L.d x) (a*b))
    (ht : ∀ x ∈ event, ∀ y, HeightRead (t x y) (L.d x) (a*b))
    (hm : ∀ x ∈ event, ∀ y i j, ‖m x y i j‖ ≤ 1)
    (hc : ∀ x ∈ event, Integrable
      (fun y => absoluteWord (z x y) (t x y) (m x y)) (ν x))
    (hi : IntegrableOn (fun x => w x * lowPf L H x *
      ∫ y, absoluteWord (z x y) (t x y) (m x y) ∂ν x) event μ) :
    (∫ x in event, w x * lowPf L H x *
      ∫ y, absoluteWord (z x y) (t x y) (m x y) ∂ν x ∂μ) ≤
      (8 * V * b^2 * D / (κ^2 * Real.exp (-1) * r^8)) * ∫ x, w x * lowPf L H x ∂μ := by
  refine two_lines L H w (fun x => ∫ y, absoluteWord (z x y) (t x y) (m x y) ∂ν x)
    event r κ (b^2) D V ha hr hκ (sq_nonneg _) hD hw hv hd hbad he hvol htest hi ?_ hheight
  intro x hx
  exact conditional_price (ν x) (z x) (t x) (m x) (L.d x) a b
    (hl x hx) ha.le hb (hz x hx) (ht x hx) (hm x hx) (hc x hx)

end RoughHarmonic

#print axioms RoughHarmonic.two_line_integral
