import XuGap.OriginalU10FreeParticleSpectrum851
import XuGap.OriginalU05SameSNAGMeasure851
namespace XuGap.NativeSchwartz
noncomputable section
open MeasureTheory BoundedContinuousFunction Real
open scoped InnerProductSpace ENNReal
variable {H:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
 (S:JointSpectrum H) (Ω:H) (ν:Measure Spatial)
 (density:H→(n:ℕ)→(Fin (n+1)→Spatial)→ℝ≥0∞)
/-- Literal scalar spectral measure of the free Fock vacuum plus the
positive-particle components on their original momentum measures. -/
def originalU10FreeFockMeasure851 (v:H):Measure FourMomentum:=
  ENNReal.ofReal (‖⟪Ω,v⟫_ℂ‖^2) • Measure.dirac (0:FourMomentum)+
    Measure.sum (fun n=>originalU10FreeParticleMeasure851 ν n (density v n))
variable (hMass:∀ v:H,originalU10FreeFockMeasure851 Ω ν density v Set.univ=ENNReal.ofReal (‖v‖^2))
 (hChar:∀ v:H,∀ x:FourMomentum,⟪v,S.U x v⟫_ℂ=
    ∫ p,translationWave x p ∂originalU10FreeFockMeasure851 Ω ν density v)
include hMass hChar in
/-- Same free Fock translation characteristic and norm identify its actual
joint spectrum, not a separate selected zero-energy projection. -/
theorem originalU10FreeFockSpectrum851 (v:H):
    S.μ v=originalU10FreeFockMeasure851 Ω ν density v:=by
  letI:=S.finite v
  letI:IsFiniteMeasure (originalU10FreeFockMeasure851 Ω ν density v):=
    ⟨by rw [hMass v];exact ENNReal.ofReal_lt_top⟩
  refine ext_of_integral_char_eq continuous_probChar probChar_ne_one
    originalMomentumBilinear_nondegenerate851 originalMomentumBilinear_cont851 ?_
  intro x
  simp_rw [originalMomentumCharCoincides851]
  rw [←S.measure (translationWave_bounded x)]
  exact hChar v x
#print axioms originalU10FreeFockSpectrum851
end
end XuGap.NativeSchwartz
