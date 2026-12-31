import ChargeLimit.SectorCriterion

/-! Uniformity in sources controlled only at the finitely many
active integers. In particular the bound covers all real angles. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Sector
open ChargeLimit.Finite Contact
open Complex MeasureTheory Filter
open scoped Topology
variable {N : ℕ+} {k : ℕ}
variable {β : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)} {l : Fin k → Paper.Field}
  {x : Fin k → Lattice N} {Z : MatrixZ}
open Ordered
open scoped SchwartzMap
variable {L : Regulators} {g : 𝓢(Points k,ℂ)}

def family (k : ℕ) (B : ℝ) := {f : ℂ → ℂ | ∀ j : Range k, ‖f j.val‖ ≤ B}

theorem uniform (hl : L.Scaling) (hg : TimeOrdered g) (h : Samples L l g) (B : ℝ) :
    TendstoUniformlyOn (fun n f => probe L l g f n)
      (fun f => ∑ j : Range k, f j.val * recovered L l g j) atTop (family k B) := by
  have he : Tendsto (fun n => ∑ j : Range k, B *
      ‖recovered L l g j - probe L l g (pick j.val) n‖) atTop (𝓝 0) := by
    have ht (j : Range k) : Tendsto (fun n => B *
        ‖recovered L l g j - probe L l g (pick j.val) n‖) atTop (𝓝 0) := by
      simpa using ((converge hl hg h j).const_sub (recovered L l g j)).norm.const_mul B
    simpa using tendsto_finsetSum (Finset.univ : Finset (Range k)) (fun j _ => ht j)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn
  intro f hf
  rw [dist_eq_norm,probe_sum hl,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt ((norm_sum_le _ _).trans ?_) hn
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_right (hf j) (norm_nonneg _)

lemma unit_angle (t : ℝ) (j : ℤ) : ‖phase t j‖ = 1 := by
  rw [phase,Complex.norm_exp]
  simp

theorem uniform_theta (hl : L.Scaling) (hg : TimeOrdered g) (h : Samples L l g) :
    TendstoUniformly (fun n t => rotated L l g t n)
      (fun t => ∑ j : Range k, phase t j.val * recovered L l g j) atTop := by
  have he := uniform hl hg h 1
  rw [Metric.tendstoUniformlyOn_iff] at he
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [he ε hε] with n hn
  intro t
  rw [← probe_eq hl hg]
  exact hn (phase t) (fun j => (unit_angle t j.val).le)

end ChargeLimit.Sector
