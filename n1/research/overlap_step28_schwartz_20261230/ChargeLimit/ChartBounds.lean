import ChargeLimit.ChartLine

/-! One neighborhood and one mixed Hessian bound independent of volume and inverse coupling. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Chart

open Haar (Edge)
open Force (Face visits faces)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β δ r : ℝ}

structure Bounds (c : SU2 → ℝ) where
  valid : IsCutoff c
  radius : ℝ
  pos : 0 < radius
  B : ℝ
  large : 1 ≤ B
  good : ∀ z : Local, ‖z‖ ≤ radius →
    0 < c (loop z.2) ∧ ContDiffAt ℝ 2 (atom c) z ∧
    ‖hessian (atom c) z - hessian (atom c) 0‖ ≤ 1/1024 ∧ ‖hessian (atom c) z‖ ≤ B

lemma close {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} (h : ContinuousAt f 0) :
    ∀ᶠ x in 𝓝 0, ‖f x - f 0‖ < 1/1024 :=
  (h.sub continuousAt_const).norm.eventually (gt_mem_nhds
    (show ‖f 0 - f 0‖ < 1/1024 by simp))

theorem bounds (hc : IsCutoff c) : Nonempty (Bounds c) := by
  have h0 : 0 < c (loop (0:Local).2) := by simpa using hc.one
  have hp := (((cutoff_smooth hc).comp (contDiff_snd (E:=ℝ))).continuous.continuousAt
    (x:=(0:Local))).eventually (lt_mem_nhds h0)
  have he := close (f:=hessian (atom c)) (continuous_hessian (smooth hc))
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp
    (hp.and (((smooth hc).eventually (by norm_num)).and he))
  refine ⟨⟨hc,r/2,half_pos hr,1+‖hessian (atom c) 0‖,le_add_of_nonneg_right (norm_nonneg (hessian (atom c) 0)),?_⟩⟩
  intro z hz
  have hm : z ∈ ball (0:Local) r := by
    rw [mem_ball,dist_zero_right]
    exact hz.trans_lt (half_lt_self hr)
  obtain ⟨a,b,d⟩ := h hm
  have e : ‖hessian (atom c) z - hessian (atom c) 0‖ < 1/1024 := d
  refine ⟨a,b,e.le,?_⟩
  linarith [norm_sub_norm_le (hessian (atom c) z) (hessian (atom c) 0)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma mixed (H : E →L[ℝ] E →L[ℝ] ℝ) (u v : E) :
    |H u v| ≤ ‖H‖ * ‖u‖ * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((H u).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H.le_opNorm u) (norm_nonneg _))

lemma Bounds.error (L : Bounds c) {z : Local} (hz : ‖z‖ ≤ L.radius) (u v : Local) :
    |hessian (atom c) z u v - hessian (atom c) 0 u v| ≤ 1/1024 * ‖u‖ * ‖v‖ :=
  (mixed (hessian (atom c) z - hessian (atom c) 0) u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (L.good z hz).2.2.1 (norm_nonneg _)) (norm_nonneg _))

lemma Bounds.cap (L : Bounds c) {z : Local} (hz : ‖z‖ ≤ L.radius) (u v : Local) :
    |hessian (atom c) z u v| ≤ L.B * ‖u‖ * ‖v‖ :=
  (mixed (hessian (atom c) z) u v).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (L.good z hz).2.2.2 (norm_nonneg _)) (norm_nonneg _))

end ChargeLimit.Chart
