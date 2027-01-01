import ChargeLimit.TreeWilson

/-! At large β a single positive factor applies simultaneously to every lattice and all based paths. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

theorem actual_minimum (k : Tangent U A) (hb : β ≠ 0) (hp : 0 ≤ factor K β) :
    IsLeast {r : ℝ | ∃ u, Feasible U u ∧ HasRate β c u r}
      (factor K β * (effective A / 4)) := by
  obtain ⟨u,D,hf,h,_,hc⟩ := realizing k
  refine ⟨⟨u,hf,?_⟩,?_⟩
  · rw [cost_unique hc h.cost]
    exact h.weight K hb
  rintro r ⟨w,⟨hs,hp'⟩,hr⟩
  obtain ⟨E,he,_⟩ := smooth_iff.mp hs
  rw [tendsto_nhds_unique hr.2 (he.weight K hb).2]
  exact mul_le_mul_of_nonneg_left ((minimum k).2 ⟨w,⟨hs,hp'⟩,he.cost⟩) hp

theorem eventual :
    ∀ᶠ β in atTop, 0 < factor K β ∧ ∀ (N : ℕ+) (U : ℝ → GaugeField N) (A : Links N),
      Tangent U A → IsLeast {r : ℝ | ∃ u, Feasible U u ∧ HasRate β c u r}
        (factor K β * (effective A / 4)) := by
  filter_upwards [(factor_limit K).eventually (lt_mem_nhds zero_lt_one),
    eventually_gt_atTop 0] with β hp hb
  exact ⟨hp,fun _ _ _ k => actual_minimum K k hb.ne' hp.le⟩

/-- Only the scalar factor multiplies the quadratic cost. The threshold
for positivity is independent of the period and of the chosen curve. -/
theorem schedule (hc : IsCutoff c) :
    ∃ z : ℝ → ℝ, Tendsto z atTop (𝓝 1) ∧
      ∀ᶠ β in atTop, 0 < z β ∧ ∀ (N : ℕ+) (U : ℝ → GaugeField N) (A : Links N),
        Tangent U A → IsLeast {r : ℝ | ∃ u, Feasible U u ∧ HasRate β c u r}
          (z β * (effective A / 4)) := by
  obtain ⟨K⟩ := Force.collar hc
  exact ⟨_,factor_limit K,eventual K⟩

end ChargeLimit.Tree
