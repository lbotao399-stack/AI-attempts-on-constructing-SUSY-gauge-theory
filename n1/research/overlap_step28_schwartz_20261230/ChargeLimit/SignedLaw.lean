import ChargeLimit.SignedRatio

/-! The coarse law of the massless vacuum. Keep the Berezin orientation until the final scalar division. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

open scoped ComplexOrder

def density (β : ℝ) (c : SU2 → ℝ) (V : GaugeField N) :=
  TreeHaar.density β c V * (gluinoIntegral (opposite N) V 0 0).re

lemma supported (hc : IsCutoff c) (h : TreeHaar.density β c V ≠ 0) : Regular V := by
  obtain ⟨U,rfl,hU⟩ := (TreeHaar.exists_positive β hc V).mp
    ((TreeHaar.nonneg β hc V).lt_of_ne h.symm)
  exact (wilsonFamily N β hc).regular U hU.ne'

lemma density_nn (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    0 ≤ density β c V := by
  unfold density
  by_cases h : TreeHaar.density β c V = 0
  · rw [h,zero_mul]
  exact mul_nonneg (TreeHaar.nonneg _ hc V)
    (Complex.le_def.mp (gluino_nonneg _ _ (supported hc h))).1

theorem orientation (β : ℝ) (hc : IsCutoff c) (V : GaugeField N) :
    partitionC β hc V = (density β c V:ℂ) * massIntegral N := by
  rw [partition_eq,density]
  by_cases h : TreeHaar.density β c V = 0
  · simp [h]
  have hr := supported hc h
  have he := Complex.conj_eq_iff_re.mp (gluino_real (opposite N) V hr 0)
  rw [oriented hr,Complex.ofReal_mul,he,mul_assoc]

lemma vac_integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Integrable (partitionC (N:=N) β hc) (gaugeMeasure N) :=
  Equation.integrable_coeff (Push.mean_tame
    (Equation.raw_tame (opposite N) (wilsonFamily N β hc) (tame_const (1:Grassmann N)))) berezinOn

theorem density_integrable (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Integrable (density (N:=N) β c) (gaugeMeasure N) := by
  apply ((vac_integrable N β hc).div_const (massIntegral N)).re.congr
  exact Eventually.of_forall fun V => by
    simp only [orientation β hc,mul_div_cancel_right₀ _ mass_ne]
    rfl

theorem vac_eq (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    Push.vacuum N β hc = (↑(∫ V, density β c V ∂gaugeMeasure N) : ℂ) * massIntegral N := by
  change (∫ V, partitionC β hc V ∂gaugeMeasure N) = _
  simp only [orientation β hc,integral_mul_const,integral_complex_ofReal]

theorem normalizer (N : ℕ+) (β : ℝ) (hc : IsCutoff c) :
    0 < ∫ V, density β c V ∂gaugeMeasure N := by
  apply (integral_nonneg (density_nn β hc)).lt_of_ne
  intro h
  apply Push.vacuum_ne N β hc
  rw [vac_eq,← h,Complex.ofReal_zero,zero_mul]

end Signed

end ChargeLimit.Thermal
