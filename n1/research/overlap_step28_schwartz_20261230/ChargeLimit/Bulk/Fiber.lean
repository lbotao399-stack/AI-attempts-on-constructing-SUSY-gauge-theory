import ChargeLimit.Bulk.Product

/-! A Gaussian-scale cube of the forty-five free links per cell has sufficient conditional mass for the full cutoff. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Haar (Links law Edge)
open LocalHaar (Space put)
open TreeHaar (Free fill)
open Force (chord faces)
open Fluctuation (pf)
variable {N : ℕ+} {β r s t a b d k u l : ℝ} {c : SU2 → ℝ} {V : GaugeField N}
  {U : GaugeField (N*2)} {F : Links (Free N)} {A : Tree.Links N} {W : LocalHaar.Window}

lemma density_lower (hc : IsCutoff c) (hb : 0 ≤ β) (hr : 0 < r) (hu : β*r^2 ≤ 1)
    (ht : ∀ g : SU2, chord g ≤ 4*r → l ≤ c g) (hl : 0 < l)
    (hv : ∀ e, chord (V e) ≤ r) :
    Gibbs.mass r ^ Fintype.card (Free N) * (fieldFactor N β * ((Real.exp (-8)*l)^96)^count N)
      ≤ TreeHaar.density β c V := by
  let G := Laplace.cap (1:Links (Free N)) r
  rw [← Gibbs.cap_mass (1:Links (Free N)) hr]
  have hi := TreeHaar.integrable β hc V
  have hg := Laplace.cap_measurable (1:Links (Free N)) r
  have hh := setIntegral_le_integral (s:=G) hi
    (Eventually.of_forall fun _ => (wilsonFamily N β hc).nonneg _)
  have he := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hi.integrableOn hg
    (f:=fun _ => fieldFactor N β * ((Real.exp (-8)*l)^96)^count N)
    (fun _ hf => weight_lower hc hb hu ht hl (fine_cube hr hv hf))
  rw [setIntegral_const,smul_eq_mul] at he
  exact he.trans hh

structure FiberBound (c : SU2 → ℝ) where
  radius : ℝ
  pos : 0 < radius
  value : ℝ
  good : 0 < value
  lower : ∀ {N : ℕ+} {β r : ℝ}, 0 ≤ β → 0 < r → β*r^2 ≤ 1 → r ≤ radius →
    ∀ {V : GaugeField N}, (∀ e, chord (V e) ≤ r) →
      fieldFactor N β * (value * r^135)^count N ≤ TreeHaar.density β c V

end ChargeLimit.Bulk
