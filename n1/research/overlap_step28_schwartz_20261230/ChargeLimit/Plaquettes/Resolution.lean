import ChargeLimit.Plaquettes.Spot

/-! At each thermal resolution the narrow Gaussian gives a uniformly bounded logarithmic test on the actual vacuum marginal. -/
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

structure Resolution (c : SU2 → ℝ) where
  threshold : ℝ
  large : 1 ≤ threshold
  value : ℝ
  pos : 0 < value
  bound : ∀ {N : ℕ+} {β t : ℝ}, 2 ≤ N.val → threshold ≤ β → 0 ≤ t →
    ∀ (z : SU2) (b : Bool) (y : Paper.Lattice (N*2)) {i j : Fin 4}, i ≠ j →
      mean β c (probe (spike β t z) b y i j) ≤ value + 12 * Real.log β / count N

theorem resolution (hc : IsCutoff c) : Nonempty (Resolution c) := by
  obtain ⟨d,C,hd,h₁,hg⟩ := Bulk.gaussian_bound
  obtain ⟨H⟩ := entropy hc (zero_le_one.trans h₁)
  refine ⟨⟨max H.threshold ((d⁻¹)^2),H.large.trans (le_max_left _ _),H.value,H.pos,?_⟩⟩
  intro N β t hn hb ht z b y i j hij
  obtain ⟨hβ,hβ'⟩ := max_le_iff.mp hb
  have hp := H.large.trans hβ
  obtain ⟨r,hr,hu,hs,_⟩ := Bulk.radius hd hp hβ'
  refine H.log_test hn hβ hr hu (spike_cont β t z) (spike_nn _ _ _) ?_ b y hij
  have ht' := Real.one_le_exp_iff.mpr ht
  have hv : 0 < β := zero_lt_one.trans_le hp
  have hg' := hg (width β t) (r/Real.exp t) (by unfold width; positivity) (by positivity)
    (width_scale hu t) ((div_le_self hr.le ht').trans hs)
  rw [spike_mass]
  refine (mul_le_mul_of_nonneg_left hg' (by positivity : 0 ≤ Real.exp t ^ 3)).trans_eq ?_
  rw [div_pow]
  field_simp

end ChargeLimit.Plaquettes
