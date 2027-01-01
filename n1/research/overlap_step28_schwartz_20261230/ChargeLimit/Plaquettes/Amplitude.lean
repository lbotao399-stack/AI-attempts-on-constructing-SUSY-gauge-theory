import ChargeLimit.Plaquettes.Signed
import ChargeLimit.ContactObstruct

/-! A deterministic scale for the literal two-point coefficient. Its definition has no lattice integral. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Plaquettes

open Contact (weight distributionAt Protected)
open Bulk (count)
open scoped SchwartzMap
variable {ι : Type} {l : Filter ι} {n : ι → ℕ+} {a β : ι → ℝ} {z : ι → ℂ}
  {R : ℝ} {c : SU2 → ℝ} {i j : Fin 4} {L : Ordered.Regulators}

def sizeAt (a β : ℝ) (z : ℂ) : ℝ := ‖z‖^2 * a^4 / β

def sizeScale (a β : ι → ℝ) (z : ι → ℂ) (r : ι) := sizeAt (a r) (β r) (z r)

lemma size_nn {a β : ℝ} (hb : 0 < β) (z : ℂ) : 0 ≤ sizeAt a β z := by
  unfold sizeAt
  positivity

lemma magnitude (N : ℕ+) (hc : IsCutoff c) (a : ℝ) {β : ℝ} (hb : 0 < β) (z : ℂ)
    (h : i ≠ j) :
    ‖Contact.amplitude N a β c z i j‖ =
      sizeAt a β z * (β * Contact.measured β c (0:Paper.Lattice N) i j) := by
  rw [Contact.amplitude,norm_mul,norm_mul,norm_pow,norm_pow,Complex.norm_real,
    Complex.norm_real,Real.norm_of_nonneg (Contact.measured_pos hc β _ h).le,
    Real.norm_eq_abs,Even.pow_abs (by decide : Even 4),sizeAt]
  field_simp

lemma two (hs : Cubes.Scaling l n a) : ∀ᶠ r in l, 2 ≤ (n r).val := by
  filter_upwards [hs.period.eventually (eventually_ge_atTop 2),
    hs.spacing.eventually (gt_mem_nhds zero_lt_one)] with r hr hu
  have he : 2 ≤ (n r : ℝ) := hr.trans (mul_le_of_le_one_right (by positivity) hu.le)
  exact_mod_cast he

theorem Thermal.amplitude (H : Thermal c R) (hc : IsCutoff c) (hs : Cubes.Scaling l n a)
    (hb : Tendsto β l atTop) (hl : ∀ᶠ r in l, Real.log (β r) ≤ R * count (n r))
    (z : ι → ℂ) (h : i ≠ j) :
    ∀ᶠ r in l, 0 ≤ sizeScale a β z r ∧
      sizeScale a β z r * H.low ≤ ‖weight n a β c z i j r‖ ∧
      ‖weight n a β c z i j r‖ ≤ sizeScale a β z r * H.hi := by
  filter_upwards [two hs,hb.eventually (eventually_ge_atTop H.threshold),hl] with r hn hr hv
  have hp := zero_lt_one.trans_le (H.large.trans hr)
  have ht : 0 ≤ sizeScale a β z r := size_nn hp _
  rw [weight,magnitude _ hc _ hp _ h]
  obtain ⟨hu,hw⟩ := H.contact hc hn hr hv 0 h
  exact ⟨ht,mul_le_mul_of_nonneg_left hu ht,mul_le_mul_of_nonneg_left hw ht⟩

end ChargeLimit.Plaquettes
