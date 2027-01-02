import TargetLocalNoise.Peak

/-! Only the one-dimensional laws enter this estimate. In particular it applies when the covariance matrix is singular. -/

namespace TargetLocalNoise
noncomputable section
open Filter Topology MeasureTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
open ProbabilityTheory
open scoped NNReal
variable {I : Type*} [Fintype I] {G : I → Ω → ℝ}
variable {m v t b : ℝ}
def Marginals (μ : Measure Ω) (G : I → Ω → ℝ) (m v : ℝ) : Prop :=
  ∀ i, ∃ c : ℝ, ∃ w : ℝ≥0, μ.map (G i) = gaussianReal c w ∧ |c| ≤ m ∧ (w:ℝ) ≤ v

theorem peak_summed (g : Marginals μ G m v) (ht : 0 ≤ t) (b : ℝ) :
    Integrable (peak G b t) μ ∧ (∫ w, peak G b t w ∂μ) ≤ Real.exp (t*(1-b)) *
      ((Fintype.card I:ℝ) * (2*Real.exp (m*t + v*t^2/2))) := by
  have h (i : I) : Integrable (fun w => paired (G i w) t) μ ∧
      (∫ w, paired (G i w) t ∂μ) ≤ 2*Real.exp (m*t + v*t^2/2) := by
    obtain ⟨c,s,hx,hc,hs⟩ := g i
    exact paired_moment hx hc hs ht
  have hsum : Integrable (fun w => ∑ i, paired (G i w) t) μ :=
    integrable_finsetSum _ (fun i _ => (h i).1)
  refine ⟨hsum.const_mul _,?_⟩
  unfold peak
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => (h i).1)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (h i).2)).trans_eq ?_
  simp [nsmul_eq_mul]

end
end TargetLocalNoise

#print axioms TargetLocalNoise.Marginals
#print axioms TargetLocalNoise.peak_summed
