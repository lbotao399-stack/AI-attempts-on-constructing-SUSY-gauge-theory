import ChargeLimit.NeumannCovariance

/-! Removal of the spectral slack, with the exact reciprocal constant. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}

def Lower (r κ : ℝ) (m : I → ℝ) (V : Space I → ℝ) : Prop :=
  ∀ x ∈ closedBall 0 r, ∀ v : Space I, κ * (∑ i, m i * (v i)^2) ≤ hess V x (m * v) v

lemma weighted_pos (hm : ∀ i, 0 < m i) (hv : v ≠ 0) : 0 < ∑ i, m i * (v i)^2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hm i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hm i) (sq_pos_of_ne_zero hi)⟩

theorem Lower.covariance_bound (hs : Lower r κ m V) (hr : 0 < r)
    (hm : ∀ i, 0 < m i) (hk : 0 < κ) (hd : Potential r V)
    (hf : Smooth r f) (hg : Smooth r g) :
    2*κ * |covariance r V f g| ≤
      mean r V (cost m f) + mean r V (cost (fun i => (m i)⁻¹) g) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[<] κ) (𝓝 κ) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  apply le_of_tendsto ((ht.const_mul 2).mul_const _)
  filter_upwards [self_mem_nhdsWithin,ht.eventually (lt_mem_nhds hk)] with t he ht
  have hl : Strong r t m V := fun x hx v hv =>
    (mul_lt_mul_of_pos_right (show t < κ from he) (weighted_pos hm hv)).trans_le (hs x hx v)
  exact hl.covariance_bound hr hm ht.le hd hf hg

lemma measurable_domain (I : Type) [Fintype I] (r : ℝ) : MeasurableSet (domain I r) :=
  MeasurableSet.pi countable_univ fun _ _ => measurableSet_Ico

lemma mean_congr (hr : 0 < r) (V : Space I → ℝ)
    (he : ∀ x ∈ closedBall 0 r, f x = g x) : mean r V f = mean r V g := by
  unfold mean moment
  rw [setIntegral_congr_fun (measurable_domain I r) (show EqOn (fun x => density V x * f x)
    (fun x => density V x * g x) (domain I r) from
    fun x hx => congrArg (density V x * ·) (he _ (radius hr hx)))]

lemma mean_scale (a : ℝ) (r : ℝ) (V f : Space I → ℝ) :
    mean r V (fun x => a * f x) = a * mean r V f := by
  unfold mean moment
  rw [← mul_div_assoc,← integral_const_mul]
  simp only [mul_left_comm a]

end ChargeLimit.Brascamp.Mesh
