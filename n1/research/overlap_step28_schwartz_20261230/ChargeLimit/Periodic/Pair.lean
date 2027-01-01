import ChargeLimit.Periodic.Fourth

/-! Combination of determinant bounds, retaining one radius even when the matrix dimensions differ. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {f : ℂ → ℂ} {R M : ℝ} {z : ℂ}
variable {E F : ℝ → ℝ} {K H q : ℝ}

lemma Fourth.plus (he : Fourth E R K) (hf : Fourth F R H) :
    Fourth (fun t => E t + F t) R (K+H) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hf
  refine ⟨a+b,fun t ht => ?_⟩
  rw [show (E t + F t + (E (-t) + F (-t)))/2 - t^2 * (a+b) =
      ((E t + E (-t))/2 - t^2 * a) + ((F t + F (-t))/2 - t^2 * b) by ring,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (ha t ht) (hb t ht))

lemma Fourth.sub (he : Fourth E R K) (hf : Fourth F R H) :
    Fourth (fun t => E t - F t) R (K+H) := by
  obtain ⟨a,ha⟩ := he
  obtain ⟨b,hb⟩ := hf
  refine ⟨a-b,fun t ht => ?_⟩
  rw [show (E t - F t + (E (-t) - F (-t)))/2 - t^2 * (a-b) =
      ((E t + E (-t))/2 - t^2 * a) + -((F t + F (-t))/2 - t^2 * b) by ring,add_mul]
  refine (abs_add_le _ _).trans (add_le_add (ha t ht) ?_)
  rw [abs_neg]
  exact hb t ht

lemma Fourth.half (he : Fourth E R K) :
    Fourth (fun t => E t / 2) R (K/2) := by
  obtain ⟨a,ha⟩ := he
  refine ⟨a/2,fun t ht => ?_⟩
  rw [show (E t / 2 + E (-t) / 2) / 2 - t^2 * (a/2) =
    ((E t + E (-t)) / 2 - t^2 * a) / 2 by ring,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_div_of_nonneg_right (ha t ht) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma Fourth.total {α : Type} [Fintype α] {V : α → ℝ → ℝ}
    (he : ∀ c, Fourth (V c) R K) :
    Fourth (fun t => ∑ c, V c t) R (Fintype.card α * K) := by
  choose a ha using he
  refine ⟨∑ c, a c,fun t ht => ?_⟩
  rw [← Finset.sum_add_distrib,Finset.sum_div,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa [mul_assoc] using (Finset.sum_le_sum (s:=Finset.univ) fun c _ => ha c t ht)

end ChargeLimit.VectorLoop.WindowBound
