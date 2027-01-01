import ChargeLimit.JointLaw.Reference

/-! Uniform variational relative entropy for the full six-plaquette law against the product thermal reference. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}
variable {W F G : Fan → ℝ} {X Y : Fan} {τ : ℝ}

theorem variational (hc : IsCutoff c) (hR : 0 ≤ R) :
    ∃ t K : ℝ, 1 ≤ t ∧ 0 < K ∧ ∀ {N : ℕ+} {β : ℝ}, 2 ≤ N.val → t ≤ β →
      Real.log β ≤ R * count N → ∀ {F : Fan → ℝ}, Continuous F →
      ∀ y : Paper.Lattice (N*2), mean β c (observe F y) ≤ Real.log (normalization β F) + K := by
  obtain ⟨d,C,hd,h₁,hg⟩ := Bulk.gaussian_bound
  obtain ⟨H⟩ := conditional hc (zero_le_one.trans h₁)
  obtain ⟨E⟩ := Plaquettes.fluctuations hc hR
  have hp := H.pos
  have he := E.upper_pos
  refine ⟨max (max H.threshold ((d⁻¹)^2)) E.threshold,
    6*(H.value + 12*R) + 3*E.hi,H.large.trans ((le_max_left _ _).trans (le_max_left _ _)),
    by positivity,?_⟩
  intro N β hn ht hl F hf y
  obtain ⟨hv,hb⟩ := max_le_iff.mp ht
  obtain ⟨hh,h₀⟩ := max_le_iff.mp hv
  have hβ := zero_lt_one.trans_le (H.large.trans hh)
  obtain ⟨r,hr,hu,hs,_⟩ := Bulk.radius hd (H.large.trans hh) h₀
  have hw := H.chain hc hn hh hr hu (Plaquettes.gaussian_pos _) (hg β r hβ hr hu hs)
    Finset.univ (tilt_cont β hf) (tilt_pos _ _) (fun X Y h =>
      congrArg _ (funext fun p => h p (Finset.mem_univ p))) y
  rw [Finset.card_univ,Haar.six,log_mean β hc hf,price] at hw
  push_cast at hw
  have hz : 12 * Real.log β / count N ≤ 12*R := by
    rw [div_le_iff₀ (Bulk.Vpos N)]
    linarith only [hl]
  rw [log_norm β hf]
  linarith only [hw,hz,total_bound E hc hn hb hl y]

end ChargeLimit.JointLaw
