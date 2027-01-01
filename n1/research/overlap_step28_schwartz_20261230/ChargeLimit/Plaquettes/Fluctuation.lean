import ChargeLimit.Plaquettes.Bounds

/-! The local mean squared deviation is of exact order inverse beta. The lower bound allows a moving center. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean scale Estimates)
open Minor (fermionic)
variable {N : ℕ+} {i j k : Fin 4} {β r s t u d A B C : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)} {L : Ordered.Regulators}
open Haar (Edge)
open Bulk (dir rank vertices pivots square changeAt hit miss pivot)
variable {e f : Edge (N*2)}
open Gibbs (kernel gaussian)
variable {w : SU2 → ℝ} {b : Bool}
variable {σ : Equiv.Perm (Fin 4)} {a : Paper.Lattice (N*2)}
variable {z : SU2} {R : ℝ}

structure Thermal (c : SU2 → ℝ) (R : ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  upper_pos : 0 < hi
  pointwise : ∀ {N : ℕ+} {β : ℝ}, 2 ≤ N.val → threshold ≤ β → Real.log β ≤ R * count N →
    ∀ (z : SU2) (b : Bool) (y : Paper.Lattice (N*2)) {i j : Fin 4}, i ≠ j →
      lo ≤ β * mean β c (variance z b y i j) ∧
      β * mean β c (variance 1 b y i j) ≤ hi

theorem fluctuations (hc : IsCutoff c) (hR : 0 ≤ R) : Nonempty (Thermal c R) := by
  obtain ⟨H⟩ := Bulk.pressure hc
  obtain ⟨E⟩ := resolution hc
  refine ⟨⟨max E.threshold (2*H.threshold),E.large.trans (le_max_left _ _),
    (Real.exp (cost E R + 1) ^ 2)⁻¹,ceiling H R,by positivity,ceiling_pos H hR,?_⟩⟩
  intro N β hn hb hl z b y i j hij
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hb
  exact ⟨lower E hc hn h₁ hR hl z b y hij,scaled_upper H hc h₂ hl b y hij⟩

theorem collapse (hc : IsCutoff c) {ι : Type*} {l : Filter ι} {β : ι → ℝ}
    (hb : Tendsto β l atTop) (n : ι → ℕ+) (b : ι → Bool) (y : ∀ r, Paper.Lattice (n r*2))
    (i j : ι → Fin 4) (hij : ∀ᶠ r in l, i r ≠ j r) :
    Tendsto (fun r => mean (β r) c (variance 1 (b r) (y r) (i r) (j r))) l (𝓝 0) := by
  obtain ⟨H⟩ := Bulk.pressure hc
  have h := (Bulk.envelope_limit H).comp hb
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (show Tendsto (fun r => 8 * Bulk.envelope H (β r)) l (𝓝 0) from
      by simpa using h.const_mul 8) ?_ ?_
  · exact Eventually.of_forall fun r => nonneg _ hc fun U => sq_nonneg _
  filter_upwards [hb.eventually (eventually_ge_atTop (2*H.threshold)),hij] with r hr hd
  exact (all_upper H hc hr _ _ hd).trans
    (mul_le_mul_of_nonneg_left (Bulk.scale_le H _ (H.large.trans (Bulk.half_beta H hr).2.2))
      (by norm_num))

end ChargeLimit.Plaquettes
