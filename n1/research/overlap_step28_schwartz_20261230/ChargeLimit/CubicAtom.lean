import ChargeLimit.ColdLimit

/-! Quantitative regularity on one square, including the actual smooth cutoff parameter. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

namespace Bounds
variable (L : Bounds c) {X Y Z : Field N}

open scoped ContDiff

lemma atom_smooth (hc : IsCutoff c) : ContDiffAt ℝ ∞ (atom c) 0 := by
  obtain ⟨K⟩ := Force.collar hc
  have h := (trace_all ∞).comp (contDiff_snd (E:=ℝ))
  have hp : K.k (trace (0:Local).2) ≠ 0 := by
    rw [trace,← K.eq]
    simpa using hc.one.ne'
  unfold atom
  simp only [K.eq]
  exact (contDiffAt_const.mul (contDiffAt_const.sub (h.contDiffAt.div_const 2))).sub
    (contDiffAt_fst.mul ((K.smooth.comp h).contDiffAt.log hp))

structure Modulus (L : Bounds c) where
  radius : ℝ
  pos : 0 < radius
  le : radius ≤ L.radius
  K : ℝ
  large : 0 < K
  drift : ∀ z : Local, ‖z‖ ≤ radius →
    ‖hessian (atom c) z - hessian (atom c) 0‖ ≤ K * ‖z‖

theorem modulus : Nonempty (Modulus L) := by
  have hh : ContDiffAt ℝ 1 (hessian (atom c)) 0 :=
    ((atom_smooth L.valid).fderiv_right (m:=2) (WithTop.coe_le_coe.mpr (le_top (a:=(2:ENat)+1)))).fderiv_right (by norm_num)
  obtain ⟨K,S,hS,h⟩ := hh.exists_lipschitzOnWith
  obtain ⟨b,hb,he⟩ := Metric.mem_nhds_iff.mp hS
  refine ⟨⟨min L.radius (b/2),lt_min L.pos (half_pos hb),min_le_left _ _,max 1 (K:ℝ),
    one_pos.trans_le (le_max_left _ _),fun z hz => ?_⟩⟩
  have hm : z ∈ S := he (by
    rw [mem_ball,dist_zero_right]
    exact (hz.trans (min_le_right _ _)).trans_lt (half_lt_self hb))
  have hd := h.dist_le_mul z hm 0 (mem_of_mem_nhds hS)
  rw [dist_eq_norm,dist_zero_right] at hd
  exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

end Bounds

end ChargeLimit.Chart
