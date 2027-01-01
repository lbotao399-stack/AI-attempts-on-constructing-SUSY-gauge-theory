import ChargeLimit.Periodic.Algebra

/-! Uniform invertibility of the normalized ghost and stability of its inverse on the smaller disk. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.WindowBound

open Matrix
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  [DecidableEq I] [Nonempty I] [DecidableEq J] [DecidableEq L] {n K M R : ℝ} {t : ℂ}
  {A B : ℂ → Mat I J} {C : ℂ → Mat J L} {D : ℂ → Mat I I}

lemma Bound.regular (hd : Bound n K D) (hd0 : D 0 = 1)
    (ht : 2*K * (n * ‖t‖) < 1) : IsUnit (D t).det ∧ ‖(D t)⁻¹‖ ≤ 2 := by
  obtain ⟨_,hh⟩ := hd.estimate t (by linarith)
  rw [hd0] at hh
  exact near_one (by linarith)

lemma Bound.inverse (hd : Bound n K D) (hd0 : D 0 = 1) :
    Bound n (2*K) (fun t => (D t)⁻¹) := by
  refine ⟨by linarith [hd.one],fun z hz => ?_⟩
  obtain ⟨hu,hh⟩ := hd.regular hd0 hz
  obtain ⟨_,hb⟩ := hd.estimate z (by linarith)
  rw [hd0,norm_sub_rev] at hb
  refine ⟨hh.trans (by linarith [hd.one]),?_⟩
  rw [hd0,Matrix.nonsing_inv_eq_ringInverse (1 : Mat I I),Ring.inverse_one]
  have hx := (norm_mul_le (D z)⁻¹ (1 - D z)).trans
    (mul_le_mul hh hb (norm_nonneg _) (by norm_num))
  rwa [mul_sub,mul_one,nonsing_inv_mul _ hu,← mul_assoc] at hx

end ChargeLimit.VectorLoop.WindowBound
