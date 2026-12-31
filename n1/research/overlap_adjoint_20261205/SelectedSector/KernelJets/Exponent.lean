import KernelJets.Products

/-! For an exponential whose derivatives cost one quadratic position factor, only its centre value carries a modulus. All variations use the unchanged complex argument. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
open Filter Topology MeasureTheory MagneticGrid
open scoped ENNReal
variable {ι : Type} [Fintype ι] {chart : Set (ι → ℝ)}

structure Exponent (K : ℕ) (u : E) (D : ℝ) (f : chart → E → ℂ) : Prop where
  rate : 0 ≤ D
  smooth : ∀ z, ContDiff ℝ K (f z)
  measure : ∀ w, Measurable (fun z => f z w)
  bounds : ∀ᶠ w in 𝓝 u, ∀ z k, 1 ≤ k → k ≤ K →
    ‖iteratedFDeriv ℝ k (f z) w‖ ≤ D^k * energy z.val

variable {f : chart → E → ℂ} (p : Exponent K u D f) (hk : 1 ≤ K)

include p in
theorem Exponent.at_points :
    ∀ᶠ w in 𝓝 u, ∀ z, priced K w (expense K Complex.exp 0 * D * energy z.val) 1
      (fun y => Complex.exp (f z y - f z w)) := by
  filter_upwards [p.bounds] with w hw z
  have hd := p.rate
  have he := energy_pos z.val
  rw [mul_assoc]
  refine exponential (by positivity) ((p.smooth z).sub contDiff_const) (by simp) ?_
  intro k h le
  rw [no_constant (p.smooth z) h le,mul_pow]
  refine (hw z k h le).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hd k))
  simpa only [pow_one] using pow_le_pow_right₀ (energy_one z.val) h

include p hk in
theorem Exponent.shift :
    Variation K u (expense K Complex.exp 0 * D) (fun _ => 1)
      (fun z w => Complex.exp (f z w - f z u)) := by
  have hd := p.rate
  have h : 0 ≤ expense K Complex.exp 0 * D := by unfold expense; positivity
  have v := p.at_points.self_of_nhds
  refine ⟨h,fun _ => zero_le_one,fun w => Complex.continuous_exp.measurable.comp
    ((p.measure w).sub (p.measure u)),v,fun δ hδ => ?_⟩
  refine ⟨_,1,h,zero_le_one,?_⟩
  have rel : ∀ᶠ w in 𝓝 u, ∀ z, priced K w (expense K Complex.exp 0 * D * energy z.val) 1
      (fun y => Complex.exp (f z y - f z u) / Complex.exp (f z w - f z u)) := by
    simp only [← Complex.exp_sub,sub_sub_sub_cancel_right]
    exact p.at_points
  simpa only [one_mul] using uniform (fun (z : chart) (_ : E) => z.val) hk
    (fun z w => Complex.exp (f z w - f z u)) (fun z => (v z).1)
    (fun _ _ => Complex.exp_ne_zero _) (fun _ => by simp) h rel hδ

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.Exponent
#print axioms XuGap.KernelJets.Exponent.at_points
#print axioms XuGap.KernelJets.Exponent.shift
