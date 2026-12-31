import IndexTransport.Spin

/-! Spin independence of the actual complex sign trace, with no continuum input. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open XuGap (ActualU1FiniteRegulator)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure
open XuGap.ActualU1WilsonFrameU01 XuGap.ActualU1WilsonGapAlgebraU01
open XuGap.ActualU1AdmittedPolarityU01
open XuGap.ActualU1PolaritySpectralU01 XuGap.ActualU1PolarityConvergenceU01
namespace IndexTransport

variable {n : ℕ} [NeZero n] {U : Config n} {β : ℝ} (g : gaugeDensity β U ≠ 0)

include g in
theorem gap (s : Fin 4 → Bool) :
    ∃ h : (kernel U s).IsHermitian, ∀ i, 1/4 ≤ (h.eigenvalues i)^2 := by
  rw [← rotated]
  exact ⟨(rotate U (signs s)).H_star,frame_gap (small U (signs s) β g)⟩

include g in
theorem equal (s t : Fin 4 → Bool) :
    signIndex (kernel U s) = signIndex (kernel U t) := by
  rw [← rotated,← rotated,holonomy g (signs s),holonomy g (signs t)]

variable (r : ActualU1FiniteRegulator) (V : r.gaugeConfig) (h : gaugeDensity r.beta V ≠ 0)
include h

theorem physical_index (s : Fin 4 → Bool) :
    signIndex (kernel V s) = (indexValue r V:ℂ) := by
  rw [← rotated]
  exact on_support r V h _

theorem exact_trace (s : Fin 4 → Bool) :
    (polarity (kernel V s)).trace = -2 * (indexValue r V:ℂ) := by
  have e := physical_index r V h s
  rw [index_slot] at e
  linear_combination -2 * e

theorem multiple (s : Fin 4 → Bool) :
    (4:ℤ) ∣ indexValue r V ↔ ∃ k : ℤ, (polarity (kernel V s)).trace = -8 * (k:ℂ) := by
  rw [exact_trace r V h]
  constructor
  · rintro ⟨k,e⟩
    refine ⟨k,?_⟩
    rw [e]
    push_cast
    ring
  · rintro ⟨k,e⟩
    refine ⟨k,?_⟩
    have p : (indexValue r V:ℂ) = 4 * (k:ℂ) := by linear_combination -e / 2
    exact_mod_cast p

end IndexTransport

#print axioms IndexTransport.gap
#print axioms IndexTransport.equal
#print axioms IndexTransport.physical_index
#print axioms IndexTransport.exact_trace
#print axioms IndexTransport.multiple
