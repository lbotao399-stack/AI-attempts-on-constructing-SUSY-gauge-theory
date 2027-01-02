import HiddenCompare
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # The local inverse coupling selected by a fixed smooth cutoff -/
namespace Paper.Occupied
open Filter Set ConnectedCutoff YM.CF
open scoped ContDiff Topology Matrix.Norms.L2Operator
noncomputable section

theorem core_log_remainder {k : ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hp : 0 < k 2) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ s : ℝ, 0 ≤ s → s < δ →
      0 < k (2-s) ∧
      |Real.log (k (2-s)) - Real.log (k 2) + _root_.deriv (fun z => Real.log (k z)) 2 * s| ≤
        C * s ^ 2 := by
  let f := fun z => Real.log (k z)
  have hf : ContDiffAt ℝ ∞ f 2 := hk.contDiffAt.log hp.ne'
  have hdf : ContDiffAt ℝ 1 (_root_.deriv f) 2 := (hf.derivWithin (m:=∞) le_rfl).of_le (by simp)
  obtain ⟨C,S,hS,hL⟩ := hdf.exists_lipschitzOnWith
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hS
    (hk.continuous.continuousAt.preimage_mem_nhds (lt_mem_nhds hp)))
  refine ⟨C,δ,C.coe_nonneg,hδ,fun s hs he => ?_⟩
  have hsub (x : ℝ) (hx : x ∈ Icc (2-s) 2) : x ∈ S ∧ 0 < k x := by
    apply hd
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith only [hx.1,hx.2,he,hδ]
  have hle : 2-s ≤ 2 := sub_le_self _ hs
  refine ⟨(hsub _ (left_mem_Icc.mpr hle)).2,?_⟩
  rcases hs.eq_or_lt with e|hs'
  · subst s; simp
  have hdif (x : ℝ) (hx : x ∈ Icc (2-s) 2) : DifferentiableAt ℝ f x :=
    ((hk.differentiable (by simp)) x).log (hsub x hx).2.ne'
  obtain ⟨c,hc,hc'⟩ := exists_deriv_eq_slope f (show 2-s < 2 by linarith)
    (fun x hx => (hdif x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hdif x (Ioo_subset_Icc_self hx)).differentiableWithinAt)
  rw [show 2-(2-s) = s by ring,eq_div_iff hs'.ne'] at hc'
  have hd' := hL.dist_le_mul 2 (hsub 2 (right_mem_Icc.mpr hle)).1 c
    (hsub c (Ioo_subset_Icc_self hc)).1
  rw [Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hc.2)] at hd'
  change |f (2-s) - f 2 + _root_.deriv f 2 * s| ≤ _
  rw [show f (2-s) - f 2 + _root_.deriv f 2 * s = (_root_.deriv f 2 - _root_.deriv f c) * s by
    rw [sub_mul,hc']; ring, abs_mul,abs_of_pos hs',sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hd'.trans (mul_le_mul_of_nonneg_left
    (by linarith only [hc.1]) C.coe_nonneg)) hs

theorem core_size (g : SU2) : size g ^ 2 = 2 - (Matrix.trace g.val).re := by
  rw [← port_chord, SU.group.chord_price, port_price]
  ring

theorem core_log_shift {w : SU2 → ℝ} (hw : IsCutoff w) :
    ∃ d C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ g : SU2, size g ^ 2 < δ →
      0 < w g ∧
      |Real.log (w g) - Real.log (w 1) + d/2 * size g ^ 2| ≤ C * size g ^ 4 := by
  obtain ⟨k,hk,h⟩ := hw.smooth
  have h1 : w 1 = k 2 := by rw [h]; norm_num
  obtain ⟨C,δ,hC,hδ,hr⟩ := core_log_remainder hk (h1 ▸ hw.one : 0 < k 2)
  refine ⟨2 * _root_.deriv (fun z => Real.log (k z)) 2,C,δ,hC,hδ,fun g hg => ?_⟩
  have h' : k (2 - size g ^ 2) = w g := by rw [core_size,sub_sub_cancel,h]
  rw [← h',h1,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    show size g ^ 4 = (size g ^ 2) ^ 2 by ring]
  exact hr _ (sq_nonneg _) hg

end
end Paper.Occupied
