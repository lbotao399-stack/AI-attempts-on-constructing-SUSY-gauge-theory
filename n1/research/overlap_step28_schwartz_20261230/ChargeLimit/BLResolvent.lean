import ChargeLimit.BLBochner

/-! Energy of the discrete Poisson solution in a spatially weighted norm. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}
variable [Fintype I] [Fintype Ω]
variable {m : I → ℝ} {κ : ℝ}

theorem Rates.resolvent (h : G.Rates w a) (hm : ∀ i, 0 ≤ m i) (hk : 0 ≤ κ)
    (hl : G.Lower w a m κ) (u : Ω → ℝ) :
    κ^2 * G.energy w m u ≤ G.energy w m (G.generator a u) := by
  let v := G.generator a u
  have he : 2 * κ * (∑ i, m i * pairing (w ∘ G.step i) (G.D i u) (G.D i v)) ≤
      κ^2 * G.energy w m u + G.energy w m v := by
    simp only [energy,pairing,Function.comp_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
    linarith only [mul_nonneg (mul_nonneg (hm i) (h.weight (G.step i x)).le)
      (sq_nonneg (κ * G.D i u x - G.D i v x))]
  have hb := mul_le_mul_of_nonneg_left (h.bochner hm hl u)
    (show 0 ≤ 2*κ by positivity)
  change κ^2 * G.energy w m u ≤ G.energy w m v
  linarith only [hb.trans he]

lemma of_solution {b : ℝ} (hf : ∀ x, G.generator a u x = f x - b) :
    G.energy w m (G.generator a u) = G.energy w m f := by
  simp only [energy,D,hf,sub_sub_sub_cancel_right]

lemma young {a b m κ : ℝ} (hm : 0 < m) :
    |2*κ*(a*b)| ≤ κ^2 * m * a^2 + m⁻¹ * b^2 := by
  apply abs_le.mpr
  constructor
  · field_simp
    linarith only [sq_nonneg (κ*m*a+b)]
  · field_simp
    linarith only [sq_nonneg (κ*m*a-b)]

end ChargeLimit.Brascamp.Grid
