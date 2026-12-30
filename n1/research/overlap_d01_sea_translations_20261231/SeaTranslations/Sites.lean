import SeaTranslations.Translation
import SeaTranslations.Observables
import SeaTranslations.Torus

/-! The coordinate budget and complex colour singlet are unchanged between arbitrarily specified sites. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaTranslations

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
variable {s : ActualU1ResidualStage} (hs : 0 < s.rho)

variable (x y : Site s.reference.geometry.n) (μ l : Fin 4) (a : Fin 3)
include hs

theorem price_at_site :
    budget s (readRow s (x,l,a)) = budget s (readRow s (y,l,a)) :=
  on_torus (fun z => budget s (readRow s (z,l,a)))
    (fun z ν => budget_exchange hs (translation ν) (axesStep_slot ν z l a)) x y

theorem singlet_at_site : singlet s x μ l = singlet s y μ l := by
  apply on_torus (fun z => singlet s z μ l) _ x y
  intro z ν
  have h := diag_exchange hs (translation ν) (fun U => forward U μ) (fun U => forward U μ)
    (axesStep_slot ν z l 0) (step_forward ν μ)
  rw [read_singlet hs,read_singlet hs] at h
  exact neg_injective h

theorem all_sites :
    ∃ μ l, ∀ x, rate s.reference.geometry.n / 8 ≤ -(singlet s x μ l).re := by
  obtain ⟨x,i,j,e⟩ := fix_link hs
  exact ⟨i,j,fun y => by rw [singlet_at_site hs y x]; exact e⟩

#print axioms XuGap.SeaTranslations.price_at_site
#print axioms XuGap.SeaTranslations.singlet_at_site
#print axioms XuGap.SeaTranslations.all_sites

end XuGap.SeaTranslations
