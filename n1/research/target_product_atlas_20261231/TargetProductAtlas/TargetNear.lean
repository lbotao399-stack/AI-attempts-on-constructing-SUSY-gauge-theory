import TargetProductAtlas.TensorDistance

/-! Euclidean integrability supplies continuity of the continuum target on a product of supported test spaces. -/

namespace TargetReconstruction.UniformOrder
open Filter Topology Set MeasureTheory
open scoped SchwartzMap ContDiff Uniformity
noncomputable section


open Paper

open Cells

variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable {G : Points V} {j : (Paper.Field → ℂ) →ₗ[ℂ] V} {c : SU2 → ℝ}
  {N : ℕ → ℕ → ℕ+} {a β : ℕ → ℕ → ℝ} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}

variable {k : ℕ} {l : Fin k → Paper.Field}


variable {o : Ops V} {o' : Ops (Paper.Field → ℂ)}

variable {D : Box k} {P : Path c N a β Z}

theorem target_near (E : Euclidean o G) (l : Fin k → Paper.Field)
    (hd : Separated D) (u : Inputs D) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ v in 𝓝 u, dist (target G j l (Boundary.tensor (vals u)))
      (target G j l (Boundary.tensor (vals v))) < ε := by
  have hK : IsCompact (rectangle D) := isCompact_univ_pi hd.compact
  obtain ⟨B,hB,hb⟩ := target_bound (j := j) E hK hd.ordered l
  obtain ⟨L,t,ht⟩ := gauge_change (D := D) {(0,0)}
  have hc : Continuous (fun v => B * changeBound L t u v) :=
    continuous_const.mul (change_continuous L t u)
  have h₀ : B * changeBound L t u u < ε := by rwa [change_self,mul_zero]
  have hi (v : Inputs D) : InBox (vals v) D := fun i => (v i).property
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h₀)] with v hv
  rw [dist_comm,dist_eq_norm]
  exact (hb _ ((hi v).on_rectangle hd) _ ((hi u).on_rectangle hd)).trans_lt
    ((mul_le_mul_of_nonneg_left (ht u v) hB).trans_lt hv)

end
end TargetReconstruction.UniformOrder
