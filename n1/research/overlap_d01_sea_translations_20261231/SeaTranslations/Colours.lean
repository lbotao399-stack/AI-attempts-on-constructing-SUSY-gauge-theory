import SeaTranslations.Sites

/-! At a predetermined site and Weyl index all three coordinate prices agree. -/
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

variable (x y : Site s.reference.geometry.n) (l : Fin 4) (a b : Fin 3)
include hs

theorem colour_at_site :
    budget s (readRow s (x,l,a)) = budget s (readRow s (x,l,0)) := by
  rw [← mixed_diag hs (f:=readRow s (x,l,a)) continuous_const,
    ← mixed_diag hs (f:=readRow s (x,l,0)) continuous_const]
  apply congrArg Complex.re
  apply rotate_three (fun k => mixed s (readRow s (x,l,k)) (readRow s (x,l,k)))
  intro k
  apply SeaRoots.compare hs (cycleSites _)
  all_goals
    intro U
    rw [idle_profile,idle_profile (s:=s) l x (k+1),cycle_row]

theorem choose_site_and_colour :
    ∃ l, ∀ x a, s.mass * gain s.reference.geometry.n ≤ budget s (readRow s (x,l,a)) := by
  obtain ⟨⟨x,l,b⟩,e⟩ := select_coordinate hs
  refine ⟨l,fun y a => ?_⟩
  rw [price_at_site hs y x,colour_at_site hs x l a,← colour_at_site hs x l b]
  exact e

#print axioms XuGap.SeaTranslations.colour_at_site
#print axioms XuGap.SeaTranslations.choose_site_and_colour

end XuGap.SeaTranslations
