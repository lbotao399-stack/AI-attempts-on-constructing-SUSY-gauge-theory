import ChargeLimit.GeneratorFrame
import ChargeLimit.NullWeights

/-! A finite family of tests for sector independence of a reading.
It suffices to cluster against generators of the vacuum space. The
averaging is at fixed physical smearing, before any short-distance
limit. The converse holds for each ergodic splitting. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.GNS.Split
open Physical Ordered
variable {m : Word → ℂ} {j k : ℕ} {v : Fin j → Word} (A : Split m k)

theorem cluster (u w : Word) : Tendsto (clusterValue m u w) atTop
    (𝓝 (∑ i, (A.p i:ℂ) * (A.M i u * A.M i w))) := by
  have hc (i : Fin A.n) : Tendsto (clusterValue (A.M i) u w) atTop
      (𝓝 (A.M i u * A.M i w)) := by
    rw [← A.number]
    exact (A.basic i).cluster u w
  apply (tendsto_finsetSum Finset.univ fun i _ => (hc i).const_mul (A.p i:ℂ)).congr
  intro n
  have hi (i : Fin A.n) : Integrable (spread (A.M i) u w n) := by
    rw [← A.number]
    exact (A.basic i).spread_integrable _ _ _
  unfold clusterValue
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => (hi i).const_mul (A.p i:ℂ))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [spread,mul_left_comm (A.p _:ℂ) (Cells.tile standard x),← Finset.mul_sum,
    A.mean (joined (Spectral.Rep.wide n x) u w)]

theorem weights_zero (h : Generates m v) {q : Fin A.n → ℂ}
    (he : ∀ t, ∑ i, q i * A.M i (v t) = 0) (i : Fin A.n) : q i = 0 := by
  have hz (w : Word) (hw : CompactWord w) : ∑ i, q i * A.M i w = 0 := by
    obtain ⟨a,ha⟩ := A.coordinates h w hw
    simp_rw [ha,Finset.mul_sum,mul_left_comm (q _)]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,he,mul_zero,Finset.sum_const_zero]
  have hn : NullWeights A.tables q := by
    intro w
    simp only [A.number]
    exact tendsto_nhds_unique (tendsto_finsetSum Finset.univ
      fun r _ => (A.cut_limit r w).const_mul (q r))
      (tendsto_const_nhds.congr fun n => (hz _ (truncated_compact n w)).symm)
  have hp := hn.isolate A.basic (A.M i)
  simpa only [A.number,A.distinct.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true] using hp

theorem frame_iff (h : Generates m v) (w : Word) :
    (∀ i, A.M i w = m w) ↔
      ∀ t, Tendsto (clusterValue m (v t) w) atTop (𝓝 (m (v t) * m w)) := by
  constructor
  · intro he t
    have ht := A.cluster (v t) w
    rw [A.mean (v t),Finset.sum_mul]
    simpa only [he,mul_assoc] using ht
  intro ht i
  have hp : (A.p i:ℂ) ≠ 0 := by exact_mod_cast (A.pos i).ne'
  apply sub_eq_zero.mp
  apply mul_left_cancel₀ hp
  rw [mul_zero]
  apply A.weights_zero h (q:=fun r => (A.p r:ℂ) * (A.M r w - m w))
  intro t
  have he := tendsto_nhds_unique (A.cluster (v t) w) (ht t)
  rw [A.mean (v t),Finset.sum_mul] at he
  simp only [mul_sub,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) (he.trans
    (Finset.sum_congr rfl fun r _ => ?_)) <;> ring

end ChargeLimit.GNS.Split
