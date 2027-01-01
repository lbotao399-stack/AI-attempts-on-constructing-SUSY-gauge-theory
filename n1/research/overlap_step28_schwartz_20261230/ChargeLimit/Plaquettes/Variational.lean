import ChargeLimit.Plaquettes.Difference

/-! A uniform continuous-test relative entropy bound against the normalized thermal law on SU(2). -/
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

theorem variational (hc : IsCutoff c) (hR : 0 ≤ R) :
    ∃ t K : ℝ, 1 ≤ t ∧ 0 < K ∧ ∀ {N : ℕ+} {β : ℝ}, 2 ≤ N.val → t ≤ β →
      Real.log β ≤ R * count N → ∀ {f : SU2 → ℝ}, Continuous f →
      ∀ (b : Bool) (y : Paper.Lattice (N*2)) {i j : Fin 4}, i ≠ j →
        mean β c (reading f b y i j) ≤ Real.log (normalization β f) + K := by
  obtain ⟨d,C,hd,h₁,hg⟩ := Bulk.gaussian_bound
  obtain ⟨H⟩ := entropy hc (zero_le_one.trans h₁)
  obtain ⟨E⟩ := Bulk.pressure hc
  have hp := H.pos
  have he := ceiling_pos E hR
  refine ⟨max (max H.threshold ((d⁻¹)^2)) (2*E.threshold),
    H.value + 12*R + ceiling E R / 2,H.large.trans ((le_max_left _ _).trans (le_max_left _ _)),
    by positivity,?_⟩
  intro N β hn ht hl f hf b y i j hij
  obtain ⟨hv,hb⟩ := max_le_iff.mp ht
  obtain ⟨hh,h₀⟩ := max_le_iff.mp hv
  have hβ := (Bulk.half_beta E hb).1
  obtain ⟨r,hr,hu,hs,_⟩ := Bulk.radius hd (H.large.trans hh) h₀
  have hm := (test_mass β hf).le.trans (hg β r hβ hr hu hs)
  have ha := H.log_test hn hh hr hu (test_cont β hf) (test_nn β hf) hm b y hij
  have hz : 12 * Real.log β / count N ≤ 12*R := by
    rw [div_le_iff₀ (Bulk.Vpos N)]
    linarith only [hl]
  have hw := scaled_upper E hc hb hl b y hij
  linarith only [difference β hc hf b y i j,ha,hz,hw]

end ChargeLimit.Plaquettes
