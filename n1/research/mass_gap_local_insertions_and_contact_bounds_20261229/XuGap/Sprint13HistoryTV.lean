import XuGap.Sprint13Original
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! A single unnormalized history measure and one strictly positive denominator.
All costs below are real densities. Integrability of each new cost is a
conclusion, so a zero Bochner integral outside its domain cannot give a bound. -/

noncomputable section
open MeasureTheory
namespace XuGap.Sprint13

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Z a b : ℝ} {f g : Ω → ℝ}

structure IntegralBound (μ : Measure Ω) (Z : ℝ) (f : Ω → ℝ) (b : ℝ) : Prop where
  integrable : Integrable f μ
  bound : (∫ ω, f ω ∂μ) / Z ≤ b

namespace IntegralBound

theorem add (hf : IntegralBound μ Z f a) (hg : IntegralBound μ Z g b) :
    IntegralBound μ Z (fun ω => f ω + g ω) (a + b) := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable, add_div]
  exact add_le_add hf.bound hg.bound

theorem scale (hf : IntegralBound μ Z f a) {r : ℝ} (hr : 0 ≤ r) :
    IntegralBound μ Z (fun ω => r * f ω) (r * a) := by
  refine ⟨hf.integrable.const_mul r, ?_⟩
  rw [integral_const_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hf.bound hr

theorem dominate (hg : IntegralBound μ Z g b) (hZ : 0 < Z)
    (hf : AEStronglyMeasurable f μ) (hn : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω) :
    IntegralBound μ Z f b := by
  have hi : Integrable f μ := hg.integrable.mono' hf (ae_of_all _ fun ω => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hn ω)]
    exact hle ω)
  exact ⟨hi, (div_le_div_of_nonneg_right
    (integral_mono hi hg.integrable hle) hZ.le).trans hg.bound⟩

theorem multiplier (hf : IntegralBound μ Z f a) (hZ : 0 < Z) (hn : ∀ ω, 0 ≤ f ω)
    {Y : Ω → ℝ} {B : ℝ} (hB : 0 ≤ B) (hy : AEStronglyMeasurable Y μ)
    (hl : ∀ ω, 0 ≤ Y ω) (hu : ∀ ω, Y ω ≤ B) :
    IntegralBound μ Z (fun ω => Y ω * f ω) (B * a) :=
  (hf.scale hB).dominate hZ (hy.mul hf.integrable.aestronglyMeasurable)
    (fun ω => mul_nonneg (hl ω) (hn ω))
    (fun ω => mul_le_mul_of_nonneg_right (hu ω) (hn ω))

end IntegralBound

namespace Original
variable {S : Type} [DecidableEq S] {n m : ℕ} (o : Original S n m)

def centered (q : Bool) (j : Choice n) (x y : Row S) : Ket m :=
  o.output j ((o.letters q).X x * (o.letters q).X y)

variable {ωs : Ω → Original S n m} {q : Bool} {x y : Row S} {j : Choice n}

/-- Two single-row inputs from Paired (2), first line. -/
theorem centered_tv (hZ : 0 < Z) (hr : ∀ ω, ((ωs ω).history q).Retained)
    (hx : IntegralBound μ Z (fun ω => ((ωs ω).history q).P x) a)
    (hy : IntegralBound μ Z (fun ω => ((ωs ω).history q).P y) b)
    (hm : AEStronglyMeasurable (fun ω => ‖(ωs ω).centered q j x y‖) μ) :
    IntegralBound μ Z (fun ω => ‖(ωs ω).centered q j x y‖) (a + b) :=
  (hx.add hy).dominate hZ hm (fun _ => norm_nonneg _)
    (fun ω => ((ωs ω).history q).ordered_norm (hr ω) j x y)

variable [Fintype S]

abbrev Index (m : ℕ) := Fin m × Bool

def hit (q : Bool) (x : Row S) (k : Index m) : ℂ := o.incidence q x k.1 k.2

def replacementCost (q : Bool) (j : Choice n) (x y : Row S) (M : ℝ) (k l : Index m) : ℝ :=
  (o.history q).cost j x y M (o.hit q x k) (o.hit q y l)

/-- The second line of Paired (2) is used with a *single* replaced row
and only the prescribed coordinates left. The factor M² is inside the
positive reading. The estimates are simultaneous on the same μ and Z. -/
theorem raw_tv {M c d : ℝ} {k l : Index m}
    (hZ : 0 < Z) (hM : 0 ≤ M) (hr : ∀ ω, ((ωs ω).history q).Retained)
    (hx : IntegralBound μ Z (fun ω => ((ωs ω).history q).P x) a)
    (hy : IntegralBound μ Z (fun ω => ((ωs ω).history q).P y) b)
    (hex : IntegralBound μ Z
      (fun ω => ((ωs ω).history q).external M ((ωs ω).hit q x k)) c)
    (hey : IntegralBound μ Z
      (fun ω => ((ωs ω).history q).external M ((ωs ω).hit q y l)) d)
    (hm : AEStronglyMeasurable (fun ω => (ωs ω).replacementCost q j x y M k l) μ) :
    IntegralBound μ Z (fun ω => (ωs ω).replacementCost q j x y M k l)
      (2 * (a + b) + 3 / 2 * (c + d)) := by
  apply (((hx.add hy).scale (show (0 : ℝ) ≤ 2 by norm_num)).add
    ((hex.add hey).scale (show (0 : ℝ) ≤ 3 / 2 by norm_num))).dominate hZ hm
  · intro ω
    unfold replacementCost History.cost
    positivity
  · intro ω
    exact ((ωs ω).history q).cost_le (hr ω) _ _ _ _ hM _ _

end Original
end XuGap.Sprint13

#print axioms XuGap.Sprint13.IntegralBound.add
#print axioms XuGap.Sprint13.IntegralBound.scale
#print axioms XuGap.Sprint13.IntegralBound.dominate
#print axioms XuGap.Sprint13.IntegralBound.multiplier
#print axioms XuGap.Sprint13.Original.centered_tv
#print axioms XuGap.Sprint13.Original.raw_tv
