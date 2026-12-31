import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! The small Hilbert-space argument needed for the actual free reference
vacuum. It uses weak spatial clustering of positive words and no Fock
Hilbert-space isomorphism or spectral theorem. -/
noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate
namespace FreeDenseClusterLite
variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem constant_inner_zero (D:Submodule ℂ H) (d:Dense (D:Set H))
    (u:ℕ→H) (C:ℝ) (hC:0≤C) (b:∀ n,‖u n‖≤C)
    (h:∀ z∈D,Tendsto (fun n=>⟪z,u n⟫_ℂ) atTop (𝓝 0))
    (v:H) (a:ℂ) (ha:∀ n,⟪v,u n⟫_ℂ=a) : a=0 := by
  by_contra hne
  have ap : 0<‖a‖ := norm_pos_iff.mpr hne
  obtain ⟨z,hz,hvz⟩ := d.exists_dist_lt v (ε:=‖a‖/(4*(C+1))) (by positivity)
  have hzlim := (h z hz).eventually (Metric.ball_mem_nhds (0:ℂ) (show 0<‖a‖/2 by positivity))
  obtain ⟨n,hn⟩ := hzlim.exists
  have hw : ‖v-z‖<‖a‖/(4*(C+1)) := by simpa [dist_eq_norm] using hvz
  have hn' : ‖⟪z,u n⟫_ℂ‖ < ‖a‖/2 := by simpa [Metric.mem_ball,dist_eq_norm] using hn
  have hx : ‖v-z‖*C≤‖a‖/4 := by
    have q : ‖v-z‖*(C+1)<‖a‖/4 := by
      have hCp : 0<4*(C+1) := by positivity
      have := (lt_div_iff₀ hCp).1 hw
      nlinarith
    have e : ‖v-z‖*C≤‖v-z‖*(C+1) := by gcongr; linarith
    exact e.trans q.le
  have e : ⟪v,u n⟫_ℂ=⟪v-z,u n⟫_ℂ+⟪z,u n⟫_ℂ := by rw [←inner_add_left]; congr 1; abel
  have bad : ‖a‖<‖a‖ := by
    calc
      ‖a‖=‖⟪v-z,u n⟫_ℂ+⟪z,u n⟫_ℂ‖ := by rw [←e,ha]
      _≤‖⟪v-z,u n⟫_ℂ‖+‖⟪z,u n⟫_ℂ‖ := norm_add_le _ _
      _≤‖v-z‖*C+‖⟪z,u n⟫_ℂ‖ := add_le_add
        ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (b n) (norm_nonneg _))) le_rfl
      _<‖a‖ := by linarith
  exact (lt_irrefl _ bad)

/-- Extending weak convergence from the generating words to their finite
linear span uses only the actual inner-product sesquilinearity. -/
theorem span_weak_zero (X:Set H) (u:ℕ→H)
    (h:∀ x∈X,Tendsto (fun n=>⟪x,u n⟫_ℂ) atTop (𝓝 0)) :
    ∀ z∈Submodule.span ℂ X,Tendsto (fun n=>⟪z,u n⟫_ℂ) atTop (𝓝 0) := by
  intro z hz
  induction hz using Submodule.span_induction with
  | mem z hz => exact h z hz
  | zero => simp
  | add x y _ _ hx hy => simpa only [inner_add_left,add_zero] using hx.add hy
  | smul c x _ hx => simpa only [inner_smul_left,mul_zero] using hx.const_mul (conj c)

/-- If every element of a dense generating set has zero inner product
with w, then w=0, by continuity of the fixed inner functional. -/
theorem dense_inner_zero (X:Set H) (d:Dense ((Submodule.span ℂ X):Set H))
    (w:H) (h:∀ x∈X,⟪x,w⟫_ℂ=0) : w=0 := by
  have e := span_weak_zero X (fun _ : ℕ=>w) fun x hx=>by
    simp [h x hx]
  exact inner_self_eq_zero.mp (constant_inner_zero _ d _ ‖w‖ (norm_nonneg _) (fun _=>le_rfl) e w
    ⟪w,w⟫_ℂ (fun _=>rfl))

#print axioms FreeDenseClusterLite.constant_inner_zero
#print axioms FreeDenseClusterLite.span_weak_zero
#print axioms FreeDenseClusterLite.dense_inner_zero
end FreeDenseClusterLite
