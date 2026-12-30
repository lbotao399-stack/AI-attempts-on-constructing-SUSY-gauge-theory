import SeaRows.SameSea
import SeaRows.Original

/-! Original ordered readout, divided by the very same Z. Both choices of chirality use the indicated spin partner, with the minus sign from the field order. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRows

set_option maxHeartbeats 1000000

open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2GaugeMass
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01

variable {n : ℕ} [NeZero n]

open MeasureTheory
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

def orderedPair (s : ActualU1ResidualStage) (f : Family s) :=
  s.read 2 (fun U => fields U (f U) (spinRow (f U)))

def densityTV (s : ActualU1ResidualStage) (f g : Family s) (U : Field s) : ℝ :=
  gaugeDensity s.reference.beta U *
    ∑ c ∈ spectrumRows U, ‖sliced U s.mass (f U) (g U) c‖

def readTV (s : ActualU1ResidualStage) (f g : Family s) : ℝ :=
  (∫ U, densityTV s f g U ∂links s) / s.Z.re

include hs in
theorem density_eq (f g : Family s) : densityTV s f g =
    fun U => sea s U * variation U (center U s.mass) (f U) (g U) :=
  funext fun U => slice_density hs U (f U) (g U)

include hs in
theorem density_ok {f g : Family s} (hf : Continuous f) (hg : Continuous g) :
    Integrable (densityTV s f g) (links s) := by
  rw [density_eq hs]
  exact variation_integrable hs (fun _ h => center_at h) (fun _ h => energy_center h)
    (fun _ h => center_bound h) hf hg

include hs in
theorem read_eq (f g : Family s) : readTV s f g = total s f g := by
  rw [readTV,density_eq hs]; rfl

def Chiral (s : ActualU1ResidualStage) (f : Family s) (σ : ℝ) : Prop :=
  ∀ U, Active s.reference.beta U s.mass → Weyl (dual (f U)) σ

include hs in
theorem weighted_pair {f : Family s} {σ : ℝ} (w : Chiral s f σ) (U : Field s) :
    -(σ:ℂ) * ((gaugeDensity s.reference.beta U : ℂ) *
      fieldWord U s.mass 2 (fields U (f U) (spinRow (f U)))) =
    ((sea s U * power U s.mass (f U) : ℝ):ℂ) := by
  by_cases hu : gaugeDensity s.reference.beta U = 0
  · simp [hu,sea]
  have h := stage_active s hs hu
  rw [actual_center h,Complex.ofReal_mul,actual_sea,mul_assoc,← signed_pair h (w U h),paired]
  ring

include hs in
theorem read_price {f : Family s} {σ : ℝ} (w : Chiral s f σ) :
    -(σ:ℂ) * orderedPair s f = (budget s f : ℂ) := by
  have hz : (s.Z.re : ℂ) = s.Z := by
    exact Complex.ext rfl (by rw [Complex.ofReal_im,stage_real])
  rw [orderedPair,ActualU1ResidualStage.read,← mul_div_assoc,budget,bracket,Complex.ofReal_div,hz,
    ActualU1ResidualStage.num,numerator,← integral_const_mul,← integral_complex_ofReal]
  congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall (weighted_pair hs w))

include hs in
theorem original_second_moment {f g : Family s} {σ : ℝ}
    (hf : Continuous f) (hg : Continuous g) (w : Chiral s f σ) :
    s.mass * readTV s f g ^ 2 ≤ (-(σ:ℂ) * orderedPair s f).re * second s g := by
  rw [read_eq hs,read_price hs w,Complex.ofReal_re]
  exact total_sq hs hf hg

include hs in
theorem original_source_bound {f g : Family s} {σ H : ℝ}
    (hf : Continuous f) (hg : Continuous g) (w : Chiral s f σ)
    (hH : 0 ≤ H) (hG : ∀ U, Active s.reference.beta U s.mass → ‖col (g U)‖ ≤ H) :
    readTV s f g ≤ H * Real.sqrt ((-(σ:ℂ) * orderedPair s f).re / s.mass) := by
  rw [read_eq hs,read_price hs w,Complex.ofReal_re]
  exact total_bound hs hf hg hH hG

#print axioms XuGap.SeaRows.orderedPair
#print axioms XuGap.SeaRows.densityTV
#print axioms XuGap.SeaRows.readTV
#print axioms XuGap.SeaRows.density_eq
#print axioms XuGap.SeaRows.density_ok
#print axioms XuGap.SeaRows.read_eq
#print axioms XuGap.SeaRows.Chiral
#print axioms XuGap.SeaRows.weighted_pair
#print axioms XuGap.SeaRows.read_price
#print axioms XuGap.SeaRows.original_second_moment
#print axioms XuGap.SeaRows.original_source_bound

end XuGap.SeaRows
