import PairedWords.Within
import PairedWords.History

/-! Integrate bounded complex readings against the two recorded laws. The estimate uses the full variation and the pointwise difference. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {p q : Ω → ℝ} {e : ℝ}
variable {B r : ℝ} {f g : Ω → ℂ}

def coupled (p : Ω → ℝ) (f : Ω → ℂ) (x : Ω) : ℂ := (p x : ℂ) * f x

def historyIntegral (ν : Measure Ω) (p : Ω → ℝ) (f : Ω → ℂ) : ℂ :=
  ∫ x, coupled p f x ∂ν

theorem Density.control (hp : Density ν p) (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) :
    ∀ᵐ x ∂ν, ‖coupled p f x‖ ≤ p x * B := by
  filter_upwards [h] with x hx
  rw [coupled,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp.pos x)]
  exact mul_le_mul_of_nonneg_left hx (hp.pos x)

theorem Density.integrable (hp : Density ν p) (hf : AEStronglyMeasurable f ν)
    (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) : Integrable (coupled p f) ν := by
  apply (hp.finite.mul_const B).mono' _ (hp.control h)
  exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hp.finite.aestronglyMeasurable).mul hf

theorem Density.size (hp : Density ν p) (h : ∀ᵐ x ∂ν, ‖f x‖ ≤ B) :
    ‖historyIntegral ν p f‖ ≤ B := by
  refine (norm_integral_le_of_norm_le (hp.finite.mul_const B) (hp.control h)).trans ?_
  rw [integral_mul_const,hp.unit,one_mul]

theorem DrawPair.point (h : DrawPair ν p q e) {x : Ω} (hg : Within B r (f x) (g x)) :
    ‖coupled p f x - coupled q g x‖ ≤ |p x - q x| * B + q x * r := by
  apply (norm_sub_le_norm_sub_add_norm_sub _ (coupled q f x) _).trans
  unfold coupled
  rw [← sub_mul,← Complex.ofReal_sub,← mul_sub,norm_mul,norm_mul,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (h.right.pos x)]
  exact add_le_add (mul_le_mul_of_nonneg_left hg.left (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hg.bound (h.right.pos _))

theorem DrawPair.integrate (h : DrawPair ν p q e)
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (hB : 0 ≤ B) (hfg : ∀ᵐ x ∂ν, Within B r (f x) (g x)) :
    ‖historyIntegral ν p f - historyIntegral ν q g‖ ≤ e * B + r := by
  have hi := h.left.integrable hf (hfg.mono fun _ hx => hx.left)
  have hj := h.right.integrable hg (hfg.mono fun _ hx => hx.right)
  have h₁ := (h.left.finite.sub h.right.finite).abs.mul_const B
  have h₂ := h.right.finite.mul_const r
  unfold historyIntegral
  rw [← integral_sub hi hj]
  refine (norm_integral_le_of_norm_le (h₁.add h₂) (hfg.mono fun x hx => h.point hx)).trans ?_
  rw [integral_add' h₁ h₂,integral_mul_const,integral_mul_const,h.right.unit,one_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h.distance hB) le_rfl

#print axioms PairedWords.coupled
#print axioms PairedWords.historyIntegral
#print axioms PairedWords.Density.control
#print axioms PairedWords.Density.integrable
#print axioms PairedWords.Density.size
#print axioms PairedWords.DrawPair.point
#print axioms PairedWords.DrawPair.integrate

end PairedWords
end
