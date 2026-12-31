import ChargeLimit.UltravioletDistance
import ChargeLimit.UltravioletBlowup

/-! The lower bound is attained at arbitrarily small physical
distances, arbitrarily many mesh spacings from the diagonal. -/
noncomputable section
open Paper MeasureTheory Filter
open scoped Topology SchwartzMap
namespace ChargeLimit.Ultraviolet
open Ordered Cubes
variable {N : ℕ+} {k : ℕ} {a r : ℝ}
open Physical Tubes
variable {L : Regulators} {g : Test}
variable {s : ℕ → ℝ} {b B δ : ℝ}

def Detected (δ ε M : ℝ) (L : Regulators) (n : ℕ) :=
  ∃ x : Fin 2 → Lattice (L.N n),
    let y := sample (L.a n) x
    y 1 3 < 0 ∧ 0 < y 0 3 ∧ M * L.a n < distance y ∧ distance y < ε ∧
      δ < factor (distance y) * ‖point L n x‖

lemma detect {M ε : ℝ} {n : ℕ} (hr : 0 < r) (hr' : r ≤ 1) (hb : 0 < b)
    (hu : (2*B)^2 * r ≤ 1) (he : 2*B*r < ε) (ha : M * L.a n < 2*b*r)
    (h : Large b B δ r L n) : Detected ((2*b)^6/4*δ) ε M L n := by
  obtain ⟨x,hx,hd⟩ := h
  have hp := mul_pos hb hr
  obtain ⟨hl,hu'⟩ := hx.bounds
  refine ⟨x,hx.earlier.trans_lt (neg_neg_of_pos hp),hp.trans_le hx.later,
    ha.trans_le hl,hu'.trans_lt he,?_⟩
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hd (show 0 < (2*b)^6/4 by positivity))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (distance_factor hb hr hr' hu hl hu') (norm_nonneg _)

theorem annulus {ι : Type} {l : Filter ι} {R : ι → Regulators} {j : ι → ℕ}
    (ha : Tendsto (fun u => (R u).a (j u)) l (𝓝 0))
    (hs : Tendsto s atTop (𝓝[>] 0)) (hp : ∀ q, 0 < s q) (hb : 0 < b)
    (h : ∀ᶠ q in atTop, ∀ᶠ u in l, Large b B δ (s q) (R u) (j u))
    {ε : ℝ} (he : 0 < ε) (M : ℝ) :
    ∀ᶠ u in l, Detected ((2*b)^6/4*δ) ε M (R u) (j u) := by
  have h0 := hs.mono_right nhdsWithin_le_nhds
  have h1 := h0.const_mul ((2*B)^2)
  have h2 := h0.const_mul (2*B)
  rw [mul_zero] at h1 h2
  obtain ⟨q,hq,hq',hu,hv⟩ := (h.and ((h0.eventually (gt_mem_nhds zero_lt_one)).and
    ((h1.eventually (gt_mem_nhds zero_lt_one)).and (h2.eventually (gt_mem_nhds he))))).exists
  have ht := ha.const_mul M
  rw [mul_zero] at ht
  filter_upwards [hq,ht.eventually (gt_mem_nhds (show 0 < 2*b*s q by have := hp q; positivity))]
    with u hw hm
  exact detect (hp q) hq'.le hb hu.le hv hm hw

end ChargeLimit.Ultraviolet
