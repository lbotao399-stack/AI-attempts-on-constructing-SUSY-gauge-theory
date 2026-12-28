import XuGap.SeparatedBound

/-!
# Passing the cutoff limit through a uniform family
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap


theorem uniform_dyadic {H : Type} [MetricSpace H] [CompleteSpace H] [Nonempty H]
    {I : Type} {l : Filter I} [l.NeBot] {A : I → H} {B : I → ℕ → H} {V : ℕ → H}
    {M : ℝ} (hm : 0 ≤ M)
    (h : ∀ i k, dist (B i k) (A i) ≤ M*(1/2)^k)
    (g : ∀ k, Tendsto (fun i => B i k) l (𝓝 (V k))) :
    Tendsto A l (𝓝 (limUnder atTop V)) ∧
    Tendsto V atTop (𝓝 (limUnder atTop V)) ∧
    ∀ k, dist (V k) (limUnder atTop V) ≤ M*(1/2)^k := by
  have hc (k : ℕ) (_ : 0 ≤ k) : dist (V k) (V (k+1)) ≤ 2*M*(1/2)^k := by
    refine le_of_tendsto ((g k).dist (g (k+1))) (Eventually.of_forall fun i => ?_)
    refine (dist_triangle_right _ _ (A i)).trans ((add_le_add (h i k) (h i (k+1))).trans ?_)
    rw [pow_succ]
    nlinarith [show 0 ≤ M*(1/2)^k by positivity]
  obtain ⟨v,hv,_⟩ := dyadic_operator_limit (by positivity : 0 ≤ 2*M) 0 hc
  rw [hv.limUnder_eq]
  have he : Tendsto (fun k : ℕ => M*((1:ℝ)/2)^k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (1:ℝ)/2) (by norm_num)).const_mul M
  have ha : Tendsto A l (𝓝 v) := by
    refine Metric.tendsto_nhds.mpr fun δ hd => ?_
    have ht : Tendsto (fun k : ℕ => M*((1:ℝ)/2)^k + dist (V k) v) atTop (𝓝 0) := by
      simpa using he.add (hv.dist (tendsto_const_nhds (x := v)))
    obtain ⟨k,hk⟩ := (ht.eventually (gt_mem_nhds (half_pos hd))).exists
    filter_upwards [Metric.tendsto_nhds.mp (g k) (δ/2) (half_pos hd)] with i hi
    have hb := h i k
    rw [dist_comm] at hb
    change M*(1/2)^k + dist (V k) v < δ/2 at hk
    linarith [dist_triangle (A i) (B i k) v,dist_triangle (B i k) (V k) v]
  exact ⟨ha,hv,fun k => le_of_tendsto ((g k).dist ha) (Eventually.of_forall (fun i => h i k))⟩

#print axioms XuGap.uniform_dyadic

end XuGap
