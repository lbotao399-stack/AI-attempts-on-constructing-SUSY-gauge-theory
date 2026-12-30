import TorusSum.Shift
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # A function that is one near a small set and zero near the other fields -/

noncomputable section

open scoped ContDiff SchwartzMap Topology Manifold
open Filter Metric SchwartzKernel Set

namespace TorusSum

variable {d : ℝ}

theorem coord_le (x : E) (μ : Fin 4) : |x μ| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x μ

/-- Two points at distance less than one period, on the same orbit, are equal. -/
theorem near_eq (hd : 0 < d) {x y : E} {k : Fin 4 → ℤ} (h : dist x y < d) (e : x = y + per d k) : k = 0 := by
  funext μ
  have h1 : |(x - y) μ| < d := (coord_le _ μ).trans_lt (by rwa [← dist_eq_norm])
  have h2 : (x - y) μ = d * k μ := by rw [e, add_sub_cancel_left, per_apply]
  rw [h2, abs_mul, abs_of_pos hd] at h1
  have h3 : |(k μ : ℝ)| < 1 := by by_contra q; push_neg at q; nlinarith
  exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)

theorem exists_patch (hd : 0 < d) {K B : Set E} (hK : IsCompact K) (Kc : K ⊆ cube d) {p : E} (small : K ⊆ closedBall p (d / 4))
    (hB : IsClosed B) (Bc : B ⊆ cube d) (KB : Away d K B) :
    ∃ F : 𝓢(E, ℂ), HasCompactSupport F ∧ tsupport F ⊆ cube d ∧ (∃ O, IsOpen O ∧ K ⊆ O ∧ ∀ x ∈ O, F x = 1) ∧
      Away d (tsupport F) B ∧ ∀ x ∈ tsupport F, ∀ y ∈ K, ∀ k, x = y + per d k → k = 0 := by
  let U : Set E := (cube d ∩ ball p (d / 2)) ∩ ⋂ k ∈ box, {x | x - per d k ∉ B}
  have hU : IsOpen U := ((isOpen_cube d).inter isOpen_ball).inter
    (isOpen_biInter_finset fun k _ => hB.isOpen_compl.preimage (by fun_prop : Continuous fun x : E => x - per d k))
  have KU : K ⊆ U := fun x hx => ⟨⟨Kc hx, closedBall_subset_ball (by linarith) (small hx)⟩,
    mem_iInter₂.2 fun k _ h => KB x hx _ h k (by abel)⟩
  obtain ⟨L, hL, KL, LU⟩ := exists_compact_between hK hU KU
  obtain ⟨u, u1, u0, -⟩ := exists_smooth_one_nhds_of_subset_interior 𝓘(ℝ, E) hK.isClosed KL
  obtain ⟨O, hO, KO, uO⟩ := eventually_nhdsSet_iff_exists.1 u1
  have h1 : ContDiff ℝ ∞ fun x => ((u x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp u.contMDiff.contDiff
  have ts : tsupport (fun x => ((u x : ℝ) : ℂ)) ⊆ L := closure_minimal (fun x hx => by
    by_contra h; exact hx (by simp [u0 x h])) hL.isClosed
  have hc : HasCompactSupport fun x => ((u x : ℝ) : ℂ) := hL.of_isClosed_subset (isClosed_tsupport _) ts
  refine ⟨ofCompact _ h1 hc, hc, fun x hx => (LU (ts hx)).1.1, ⟨O, hO, KO, fun x hx => ?_⟩, fun x hx y hy k e => ?_, fun x hx y hy k e => ?_⟩
  · change ((u x : ℝ) : ℂ) = 1
    rw [uO x hx, Complex.ofReal_one]
  · have q := LU (ts hx)
    have kb : k ∈ box := mem_box hd (Bc hy) (e ▸ q.1.1)
    exact mem_iInter₂.1 q.2 k kb (by rw [e, add_sub_cancel_right]; exact hy)
  · have a : dist x p < d / 2 := (LU (ts hx)).1.2
    have b : dist y p ≤ d / 4 := small hy
    refine near_eq hd ?_ e
    calc dist x y ≤ dist x p + dist y p := dist_triangle_right _ _ _
      _ < d := by linarith

end TorusSum
